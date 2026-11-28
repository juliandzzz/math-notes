module

public import Mathlib
public meta import WebMeta



@[expose] public section

universe u v w x y

open scoped BigOperators

namespace DiscreteMathematics.DistributedModels

/-- A numbering of each vertex's incident channels by the natural numbers `1,...,degree(v)`.
The lower bound and injectivity make the numbering a bijection onto this finite range. -/
structure PortNumbering {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] where
  number : ∀ {u v}, G.Adj u v → ℕ
  inRange : ∀ {u v} (h : G.Adj u v), 1 ≤ number h ∧ number h ≤ G.degree u
  injectiveAt : ∀ (v : V) {u w} (hu : G.Adj v u) (hw : G.Adj v w),
    number hu = number hw → u = w

/-- A deterministic processor protocol on a finite, simple, undirected communication graph.
Each processor starts from its own input and state; outgoing messages are chosen separately for
each incident channel, and a transition uses only its current state and its received messages.
Messages indexed by non-neighbors are discarded by `synchronousRound`. -/
@[book_ref "dm-da-def-computational-model"]
structure DistributedGraphAlgorithm {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] where
  Input : Type v
  State : Type w
  Message : Type x
  Output : Type y
  ports : PortNumbering G
  encodeMessage : Message → List Bool
  initial : Input → State
  send : State → ℕ → Option Message
  transition : State → (ℕ → Option Message) → State
  output : State → Option Output

/-- Deliver a channel message under the receiver's local port number. Local injectivity of
ports makes the witnessing sender unique; classical selection only chooses its witness. -/
noncomputable def incomingMessage {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (A : DistributedGraphAlgorithm G) (state : V → A.State)
    (v : V) (port : ℕ) : Option A.Message := by
  classical
  exact if h : ∃ u, ∃ hadj : G.Adj u v, A.ports.number hadj.symm = port then
    A.send (state (Classical.choose h))
      (A.ports.number (Classical.choose (Classical.choose_spec h)))
  else none

/-- Inbound messages are determined by the old states of the incident senders. -/
theorem incomingMessage_congr {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (A : DistributedGraphAlgorithm G) (v : V)
    (state state' : V → A.State) (hstate : ∀ u, G.Adj u v → state u = state' u)
    (port : ℕ) :
    incomingMessage A state v port = incomingMessage A state' v port := by
  classical
  unfold incomingMessage
  by_cases hroute : ∃ u, ∃ hadj : G.Adj u v, A.ports.number hadj.symm = port
  · have hadj : G.Adj (Classical.choose hroute) v :=
      Classical.choose (Classical.choose_spec hroute)
    have hs := hstate (Classical.choose hroute) hadj
    simp [hroute, hs]
  · simp [hroute]

/-- One reliable synchronous round: every directed edge carries the message its sender
prepares for that channel, and each receiver updates from its old state and complete inbox. -/
@[book_ref "dm-da-def-synchronous"]
noncomputable def synchronousRound {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (A : DistributedGraphAlgorithm G) (state : V → A.State) :
    V → A.State :=
  fun v => A.transition (state v) (fun port => incomingMessage A state v port)

/-- State after `t` synchronous rounds from the given per-vertex initial inputs; time zero
is the initial configuration, and round transitions are deterministic and reliable. -/
noncomputable def runSynchronousRounds {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (A : DistributedGraphAlgorithm G) (input : V → A.Input) :
    ℕ → V → A.State
  | 0 => fun v => A.initial (input v)
  | t + 1 => synchronousRound A (runSynchronousRounds A input t)

/-- The message-passing bandwidth model. A fixed `CONGEST` constant bounds each finite
bit-string message by a constant multiple of `log₂(n + 1)`; `LOCAL` permits every finite
message length. -/
@[book_ref "dm-da-def-local-congest"]
inductive MessagePassingModel where
  | LOCAL
  | CONGEST (constant : ℕ)
  deriving DecidableEq, Repr

/-- Whether a finite bit-string message is allowed in the selected model on an `n`-vertex
graph. The `constant + 1` factor encodes a positive fixed constant in the asymptotic bound. -/
@[book_ref "dm-da-def-local-congest"]
def MessageAllowed (model : MessagePassingModel) {V : Type u} [Fintype V]
    (message : List Bool) : Prop :=
  match model with
  | .LOCAL => True
  | .CONGEST constant =>
      message.length ≤ (constant + 1) * Nat.log2 (Fintype.card V + 1)

/-- A processor protocol respects `LOCAL` or `CONGEST` when every bit-string encoding sent on
an incident port in every local state satisfies that model's per-message size constraint. -/
@[book_ref "dm-da-def-local-congest"]
def RespectsMessageModel {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (A : DistributedGraphAlgorithm G)
    (model : MessagePassingModel) : Prop :=
  ∀ (u v : V) (h : G.Adj u v) (state : A.State) (message : A.Message),
    A.send state (A.ports.number h) = some message →
      MessageAllowed model (V := V) (A.encodeMessage message)

/-- Pairwise distinct vertex identifiers in the textbook range `[1, n^c]`, where `c` is
a fixed natural constant. -/
@[book_ref "dm-da-def-local-congest"]
def IdentifierAssignment {V : Type u} [Fintype V] (c : ℕ) (id : V → ℕ) : Prop :=
  Function.Injective id ∧ ∀ v, 1 ≤ id v ∧ id v ≤ (Fintype.card V) ^ c

/-- The first round by whose end every processor has produced an output, or `none` if no
such round exists. Round zero denotes an output already available initially. -/
@[book_ref "dm-da-def-complexity"]
noncomputable def outputCompletionRound {V : Type u} [Fintype V] {O : Type v}
    (outputs : ℕ → V → Option O) : Option ℕ :=
  by
    classical
    exact if h : ∃ t, ∀ v, (outputs t v).isSome then some (Nat.find h) else none

/-- Number of directed transmissions on graph edges in one round. The ordered pair
`(u,v)` counts the message from `u` to `v` separately from the reverse direction. -/
@[book_ref "dm-da-def-complexity"]
def directedMessagesInRound {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : Type v} (messages : V → V → Option M) : ℕ :=
  ∑ u : V, ∑ v : V, if G.Adj u v ∧ (messages u v).isSome then 1 else 0

/-- Total number of directed messages sent during the first `rounds` rounds. -/
@[book_ref "dm-da-def-complexity"]
def messageComplexity {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : Type v} (messages : ℕ → V → V → Option M)
    (rounds : ℕ) : ℕ :=
  ∑ t ∈ Finset.range rounds, directedMessagesInRound (G := G) (messages (t + 1))

/-- A legal input class at fixed size is finite; its worst-case cost is the maximum cost over
that class. -/
@[book_ref "dm-da-def-complexity"]
def worstCaseComplexity {I : Type u} [Fintype I] [Nonempty I] (cost : I → ℕ) : ℕ :=
  Finset.univ.sup cost

/-- The radius-`r` ball about `root`, represented using Mathlib's graph distance and an
explicit reachability witness, so disconnected vertices are never included through the
junk value of `SimpleGraph.dist`. -/
def HopBall {V : Type u} (G : SimpleGraph V) (root : V) (r : ℕ) :=
  {v : V // G.Reachable root v ∧ G.dist root v ≤ r}

/-- The root as a point of every nonnegative-radius graph ball. -/
def rootInHopBall {V : Type u} (G : SimpleGraph V) (root : V) (r : ℕ) :
    HopBall G root r :=
  ⟨root, .rfl, by simp⟩

/-- Isomorphism of rooted radius-`r` views, preserving all supplied local labels, induced
adjacency, and local port numbers. Labels can package the initial input, identifiers, or
root marker; no global vertex names are assumed observable. -/
structure RootedNeighborhoodIso {V : Type u} {W : Type v} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (root : V) (root' : W) (r : ℕ)
    {Label : Type w} (labels : V → Label) (labels' : W → Label)
    (ports : PortNumbering G) (ports' : PortNumbering H) where
  equiv : HopBall G root r ≃ HopBall H root' r
  rootPreserving : equiv (rootInHopBall G root r) = rootInHopBall H root' r
  labelsPreserving : ∀ x, labels x.1 = labels' (equiv x).1
  adjacencyPreserving : ∀ x y, G.Adj x.1 y.1 ↔ H.Adj (equiv x).1 (equiv y).1
  portsPreserving : ∀ x y (h : G.Adj x.1 y.1),
    ports.number h = ports'.number ((adjacencyPreserving x y).mp h)

/-- After `t` rounds the state at a vertex depends only on initial inputs in its radius-`t`
ball. More precisely, two input assignments agreeing on that ball induce the same state.
The proof uses synchronous delivery and deterministic local transitions, but no message-size
bound. -/
@[book_ref "dm-da-exer-radius"]
theorem runSynchronousRounds_eq_of_input_agreement
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (A : DistributedGraphAlgorithm G) (hconn : G.Connected)
    (input input' : V → A.Input) : ∀ (t : ℕ) (v : V),
      (∀ w, G.Reachable v w → G.dist v w ≤ t → input w = input' w) →
      runSynchronousRounds A input t v = runSynchronousRounds A input' t v := by
  intro t
  induction t with
  | zero =>
      intro v h
      have hroot : input v = input' v := h v .rfl (by simp)
      simp [runSynchronousRounds, hroot]
  | succ t ih =>
      intro v h
      have hcenter : ∀ w, G.Reachable v w → G.dist v w ≤ t → input w = input' w := by
        intro w hw hd
        exact h w hw (le_trans hd (Nat.le_succ t))
      change A.transition (runSynchronousRounds A input t v)
          (fun port => incomingMessage A (runSynchronousRounds A input t) v port) =
        A.transition (runSynchronousRounds A input' t v)
          (fun port => incomingMessage A (runSynchronousRounds A input' t) v port)
      have hstate := ih v hcenter
      have hneighborState : ∀ u, G.Adj u v →
          runSynchronousRounds A input t u = runSynchronousRounds A input' t u := by
        intro u hadj
        have huBall : ∀ w, G.Reachable u w → G.dist u w ≤ t → input w = input' w := by
          intro w huw hdist
          have huv : G.dist v u = 1 := G.dist_eq_one_iff_adj.mpr hadj.symm
          have htriangle : G.dist v w ≤ G.dist v u + G.dist u w := hconn.dist_triangle
          rw [huv] at htriangle
          have hvw : G.Reachable v w := hconn v w
          have hbound : G.dist v w ≤ t + 1 := by omega
          exact h w hvw hbound
        exact ih u huBall
      have hinbox :
          (fun port => incomingMessage A (runSynchronousRounds A input t) v port) =
          (fun port => incomingMessage A (runSynchronousRounds A input' t) v port) := by
        funext port
        exact incomingMessage_congr A v (runSynchronousRounds A input t)
          (runSynchronousRounds A input' t) hneighborState port
      exact congrArg₂ A.transition hstate hinbox

/-- A broadcasting task is correct at time `t` when every processor outputs an encoding
of the bit/value initially held by the designated root. -/
def RootedBroadcastCorrectAt {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (A : DistributedGraphAlgorithm G) (root : V)
    (encode : A.Input → A.Output) (input : V → A.Input) (t : ℕ) : Prop :=
  ∀ v, A.output (runSynchronousRounds A input t v) = some (encode (input root))

/-- A root-held value cannot be broadcast to a vertex before the graph distance to that
vertex: if two executions differ only at the root, have distinct encoded root values, and
both correctly broadcast, the number of rounds is at least that distance. -/
@[book_ref "dm-da-ex-locality"]
theorem rooted_broadcast_latency_lower_bound
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (A : DistributedGraphAlgorithm G) (hconn : G.Connected) (root v : V) (t : ℕ)
    (encode : A.Input → A.Output) (hencode : Function.Injective encode)
    (input input' : V → A.Input) (hdiff : input root ≠ input' root)
    (hsame : ∀ u, u ≠ root → input u = input' u)
    (hcorrect : RootedBroadcastCorrectAt A root encode input t)
    (hcorrect' : RootedBroadcastCorrectAt A root encode input' t) :
    G.dist root v ≤ t := by
  by_contra hnot
  have hlate : t < G.dist root v := Nat.lt_of_not_ge hnot
  have hball : ∀ w, G.Reachable v w → G.dist v w ≤ t → input w = input' w := by
    intro w _ hdist
    by_cases hroot : w = root
    · subst w
      have hsymm : G.dist v root = G.dist root v := G.dist_comm
      rw [hsymm] at hdist
      omega
    · exact hsame w hroot
  have hstate := runSynchronousRounds_eq_of_input_agreement A hconn input input' t v hball
  have houtput := congrArg A.output hstate
  have hcorrectAt := hcorrect v
  have hcorrectAt' := hcorrect' v
  have hencoded : encode (input root) = encode (input' root) := by
    apply Option.some.inj
    calc
      some (encode (input root)) = A.output (runSynchronousRounds A input t v) := hcorrectAt.symm
      _ = A.output (runSynchronousRounds A input' t v) := houtput
      _ = some (encode (input' root)) := hcorrectAt'
  exact hdiff (hencode hencoded)

/-- A neighbor `u` is a valid BFS parent of `v` from `root` precisely when the edge
joins `u` to `v` and `u` is one level nearer the root. -/
def IsBFSParent {V : Type u} (G : SimpleGraph V) (root v u : V) : Prop :=
  G.Adj u v ∧ G.dist root u + 1 = G.dist root v

/-- If two shortest paths arrive at `v` simultaneously, either predecessor is a valid
BFS parent. This property does not use identifiers; deterministic tie-breaking only chooses
which valid predecessor is recorded. -/
@[book_ref "dm-da-exer-tie"]
theorem simultaneous_shortest_arrivals_are_bfs_parents
    {V : Type u} {G : SimpleGraph V} (root v u w : V) (d : ℕ)
    (hu : G.Adj u v) (hw : G.Adj w v)
    (huDist : G.dist root u + 1 = d) (hwDist : G.dist root w + 1 = d)
    (hvDist : G.dist root v = d) :
    IsBFSParent G root v u ∧ IsBFSParent G root v w := by
  constructor <;> constructor
  · exact hu
  · omega
  · exact hw
  · omega

/-- A flooding processor is uninformed, or informed with its chosen parent (`none` at the root)
and a flag recording whether it will send `INFORM` in the next round. -/
inductive FloodingState (V : Type u) where
  | uninformed
  | informed (parent : Option V) (willSend : Bool)

/-- Whether a flooding state has received `INFORM`. -/
def FloodingState.isInformed {V : Type u} : FloodingState V → Prop
  | .uninformed => False
  | .informed _ _ => True

instance {V : Type u} (s : FloodingState V) : Decidable s.isInformed := by
  cases s with
  | uninformed => exact isFalse (by simp [FloodingState.isInformed])
  | informed _ _ => exact isTrue trivial

/-- Whether an informed vertex will send in the next round. -/
def FloodingState.isSending {V : Type u} : FloodingState V → Prop
  | .uninformed => False
  | .informed _ willSend => True ∧ willSend = true

instance {V : Type u} (s : FloodingState V) : Decidable s.isSending := by
  cases s with
  | uninformed => exact isFalse (by simp [FloodingState.isSending])
  | informed _ willSend =>
      cases willSend with
      | false => exact isFalse (by simp [FloodingState.isSending])
      | true => exact isTrue (by simp [FloodingState.isSending])

/-- The parent recorded by an informed processor; an uninformed processor has no parent. -/
def FloodingState.parent? {V : Type u} : FloodingState V → Option V
  | .uninformed => none
  | .informed parent _ => parent

abbrev IncidentChannel {V : Type u} (G : SimpleGraph V) (v : V) :=
  {u : V // G.Adj v u}

/-- A fixed deterministic tie-breaking rule for simultaneous arrivals. It chooses the least
receiver-local port among currently forwarding incident channels, without consulting vertex IDs. -/
structure FloodingTieBreak {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] where
  ports : PortNumbering G
  choose : ∀ v (senders : Finset (IncidentChannel G v)), senders.Nonempty →
    IncidentChannel G v
  choose_mem : ∀ v senders h, choose v senders h ∈ senders
  choose_minPort : ∀ v senders h channel, channel ∈ senders →
    ports.number (choose v senders h).property ≤ ports.number channel.property

/-- Senders that can deliver `INFORM` to `v` in a flooding round. -/
def floodingSenders {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (state : V → FloodingState V) (v : V) : Finset (IncidentChannel G v) :=
  Finset.univ.filter (fun u => (state u.1).isSending)

@[simp] theorem floodingSenders_nonempty_iff {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (state : V → FloodingState V) (v : V) :
    (floodingSenders (G := G) state v).Nonempty ↔
      ∃ u, G.Adj u v ∧ (state u).isSending := by
  constructor
  · rintro ⟨u, hu⟩
    rcases Finset.mem_filter.mp hu with ⟨_, hinformed⟩
    exact ⟨u.1, u.2.symm, hinformed⟩
  · rintro ⟨u, hadj, hinformed⟩
    exact ⟨⟨u, hadj.symm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinformed⟩⟩

/-- One flooding transition: informed processors retain their parent and do not forward again;
an uninformed processor receiving `INFORM` adopts one sender and becomes active for its next round. -/
@[book_ref "dm-da-def-flooding"]
noncomputable def floodingRound {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (tieBreak : FloodingTieBreak G)
    (state : V → FloodingState V) : V → FloodingState V :=
  fun v =>
    match state v with
    | .informed parent _ => .informed parent false
    | .uninformed =>
        let senders := floodingSenders (G := G) state v
        if h : senders.Nonempty then
          .informed (some (tieBreak.choose v senders h).1) true
        else .uninformed

/-- The root is informed at time zero with no parent and is active for round one; later
configurations follow the synchronous flooding transition. -/
noncomputable def floodingStates {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (tieBreak : FloodingTieBreak G) (root : V) : ℕ → V → FloodingState V := by
  classical
  exact Nat.rec (fun v => if v = root then .informed none true else .uninformed)
    (fun _ state => floodingRound (G := G) tieBreak state)

/-- An uninformed vertex becomes informed in the next round exactly when an active neighbor
sends it `INFORM`. -/
theorem floodingRound_isInformed_iff {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (tieBreak : FloodingTieBreak G)
    (state : V → FloodingState V) (v : V) :
    (floodingRound (G := G) tieBreak state v).isInformed ↔
      (state v).isInformed ∨ ∃ u, G.Adj u v ∧ (state u).isSending := by
  classical
  cases hstate : state v with
  | uninformed =>
      have hstep : (floodingRound (G := G) tieBreak state v).isInformed ↔
          (floodingSenders (G := G) state v).Nonempty := by
        by_cases hsenders : (floodingSenders (G := G) state v).Nonempty
        · simp [floodingRound, hstate, hsenders, FloodingState.isInformed]
        · simp [floodingRound, hstate, hsenders, FloodingState.isInformed]
      rw [hstep]
      constructor
      · intro hs
        exact Or.inr ((floodingSenders_nonempty_iff (G := G) state v).mp hs)
      · rintro (hfalse | hsenders)
        · exact False.elim hfalse
        · exact (floodingSenders_nonempty_iff (G := G) state v).mpr hsenders
  | informed parent =>
      simp [floodingRound, hstate, FloodingState.isInformed]

/-- A vertex sends in the next round exactly when it is newly informed in the current
transition; already informed vertices never forward a second time. -/
theorem floodingRound_isSending_iff {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (tieBreak : FloodingTieBreak G)
    (state : V → FloodingState V) (v : V) :
    (floodingRound (G := G) tieBreak state v).isSending ↔
      ¬(state v).isInformed ∧ ∃ u, G.Adj u v ∧ (state u).isSending := by
  classical
  cases hstate : state v with
  | uninformed =>
      have hstep : (floodingRound (G := G) tieBreak state v).isSending ↔
          (floodingSenders (G := G) state v).Nonempty := by
        by_cases hsenders : (floodingSenders (G := G) state v).Nonempty
        · simp [floodingRound, hstate, hsenders, FloodingState.isSending]
        · simp [floodingRound, hstate, hsenders, FloodingState.isSending]
      rw [hstep]
      constructor
      · intro hs
        exact ⟨by simp [FloodingState.isInformed],
          (floodingSenders_nonempty_iff (G := G) state v).mp hs⟩
      · rintro ⟨_, hsenders⟩
        exact (floodingSenders_nonempty_iff (G := G) state v).mpr hsenders
  | informed parent willSend =>
      simp [floodingRound, hstate, FloodingState.isSending, FloodingState.isInformed]

/-- In a connected graph, a vertex has distance at most `t+1` from the root exactly when it
was already within distance `t` or has a neighbor within distance `t`. -/
private theorem dist_le_succ_iff_neighbor {V : Type u} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (root v : V) (t : ℕ) :
    G.dist root v ≤ t + 1 ↔
      G.dist root v ≤ t ∨ ∃ u, G.Adj u v ∧ G.dist root u ≤ t := by
  constructor
  · intro hv
    by_cases hvt : G.dist root v ≤ t
    · exact Or.inl hvt
    · right
      have hdist : G.dist root v = t + 1 := by omega
      have hne : v ≠ root := by
        intro heq
        subst v
        have hself : G.dist root root = 0 := G.dist_self
        omega
      have hdist' : G.dist v root = t + 1 := by
        rw [G.dist_comm]
        exact hdist
      obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v root
      have hp' : p.length = t + 1 := hp.trans hdist'
      obtain ⟨u, hadj, q, heq⟩ := p.exists_eq_cons_of_ne hne
      rw [heq, SimpleGraph.Walk.length_cons] at hp'
      have hq : q.length = t := by omega
      have huDist : G.dist root u ≤ t := by
        have hle : G.dist root u ≤ q.reverse.length := G.dist_le q.reverse
        simpa [SimpleGraph.Walk.length_reverse, hq] using hle
      exact ⟨u, hadj.symm, huDist⟩
  · rintro (hv | ⟨u, hadj, hu⟩)
    · exact Nat.le_trans hv (Nat.le_succ t)
    · have huv : G.dist u v = 1 := G.dist_eq_one_iff_adj.mpr hadj
      have htriangle : G.dist root v ≤ G.dist root u + G.dist u v := hconn.dist_triangle
      rw [huv] at htriangle
      omega

/-- The next distance layer is reached precisely from a neighbor in the preceding layer. -/
theorem dist_le_succ_iff_layer_neighbor {V : Type u} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (root v : V) (t : ℕ) :
    G.dist root v ≤ t + 1 ↔
      G.dist root v ≤ t ∨ ∃ u, G.Adj u v ∧ G.dist root u = t := by
  constructor
  · intro hv
    by_cases hvt : G.dist root v ≤ t
    · exact Or.inl hvt
    · rcases (dist_le_succ_iff_neighbor hconn root v t).mp hv with hle | ⟨u, hadj, huLe⟩
      · exact False.elim (hvt hle)
      · right
        have huv : G.dist u v = 1 := G.dist_eq_one_iff_adj.mpr hadj
        have htriangle : G.dist root v ≤ G.dist root u + G.dist u v := hconn.dist_triangle
        rw [huv] at htriangle
        have hvDistance : G.dist root v = t + 1 := by omega
        have huLower : t ≤ G.dist root u := by omega
        exact ⟨u, hadj, le_antisymm huLe huLower⟩
  · rintro (hv | ⟨u, hadj, hu⟩)
    · exact Nat.le_trans hv (Nat.le_succ t)
    · have huv : G.dist u v = 1 := G.dist_eq_one_iff_adj.mpr hadj
      have htriangle : G.dist root v ≤ G.dist root u + G.dist u v := hconn.dist_triangle
      rw [huv, hu] at htriangle
      omega

/-- A vertex in layer `t+1` is exactly an uninformed vertex adjacent to a vertex in layer `t`. -/
theorem dist_eq_succ_iff_frontier_neighbor {V : Type u} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (root v : V) (t : ℕ) :
    G.dist root v = t + 1 ↔
      ¬ G.dist root v ≤ t ∧ ∃ u, G.Adj u v ∧ G.dist root u = t := by
  constructor
  · intro hv
    have hnot : ¬ G.dist root v ≤ t := by omega
    have hle : G.dist root v ≤ t + 1 := by omega
    rcases (dist_le_succ_iff_layer_neighbor hconn root v t).mp hle with hbad | hfrontier
    · exact False.elim (hnot hbad)
    · exact ⟨hnot, hfrontier⟩
  · rintro ⟨hnot, hfrontier⟩
    have hle : G.dist root v ≤ t + 1 :=
      (dist_le_succ_iff_layer_neighbor hconn root v t).mpr (Or.inr hfrontier)
    omega

/-- At every time, the informed vertices are exactly the radius-`t` ball, while the vertices
that will send are exactly those in distance layer `t`. -/
theorem flooding_frontier_invariants {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (tieBreak : FloodingTieBreak G)
    (hconn : G.Connected) (root : V) :
    ∀ (t : ℕ) (v : V),
      ((floodingStates (G := G) tieBreak root t v).isInformed ↔ G.dist root v ≤ t) ∧
      ((floodingStates (G := G) tieBreak root t v).isSending ↔ G.dist root v = t) := by
  intro t
  induction t with
  | zero =>
      intro v
      by_cases hroot : v = root
      · subst v
        simp [floodingStates, FloodingState.isInformed, FloodingState.isSending]
      · have hroot' : root ≠ v := fun heq => hroot heq.symm
        simp [floodingStates, FloodingState.isInformed, FloodingState.isSending, hroot, hroot',
          hconn.dist_eq_zero_iff]
  | succ t ih =>
      intro v
      have hinfoAt : ∀ u, (floodingStates (G := G) tieBreak root t u).isInformed ↔
          G.dist root u ≤ t := fun u => (ih u).1
      have hsendAt : ∀ u, (floodingStates (G := G) tieBreak root t u).isSending ↔
          G.dist root u = t := fun u => (ih u).2
      constructor
      · change (floodingRound (G := G) tieBreak
          (floodingStates (G := G) tieBreak root t) v).isInformed ↔ G.dist root v ≤ t + 1
        rw [floodingRound_isInformed_iff (G := G) tieBreak
          (floodingStates (G := G) tieBreak root t) v]
        simp_rw [hinfoAt, hsendAt]
        exact (dist_le_succ_iff_layer_neighbor hconn root v t).symm
      · change (floodingRound (G := G) tieBreak
          (floodingStates (G := G) tieBreak root t) v).isSending ↔ G.dist root v = t + 1
        rw [floodingRound_isSending_iff (G := G) tieBreak
          (floodingStates (G := G) tieBreak root t) v]
        simp_rw [hinfoAt, hsendAt]
        exact (dist_eq_succ_iff_frontier_neighbor hconn root v t).symm

/-- Flooding informs a vertex exactly at the end of the round equal to its distance from the root. -/
theorem flooding_informed_iff_distance_le {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (tieBreak : FloodingTieBreak G)
    (hconn : G.Connected) (root : V) :
    ∀ (t : ℕ) (v : V),
      (floodingStates (G := G) tieBreak root t v).isInformed ↔ G.dist root v ≤ t := by
  intro t v
  exact (flooding_frontier_invariants (G := G) tieBreak hconn root t v).1

/-- The active senders in flooding at time `t` are precisely the vertices at distance `t`. -/
theorem flooding_sending_iff_distance_eq {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (tieBreak : FloodingTieBreak G)
    (hconn : G.Connected) (root : V) :
    ∀ (t : ℕ) (v : V),
      (floodingStates (G := G) tieBreak root t v).isSending ↔ G.dist root v = t := by
  intro t v
  exact (flooding_frontier_invariants (G := G) tieBreak hconn root t v).2

/-- A rooted spanning tree as a parent map: the root has no parent, every other vertex has
one adjacent parent, and parent links strictly decrease distance to the root. These clauses
make parent chains terminate at the root and exclude cycles. -/
structure RootedBFSTree {V : Type u} [Fintype V] (G : SimpleGraph V) (root : V) where
  parent : V → Option V
  rootHasNoParent : parent root = none
  everyOtherHasParent : ∀ v, v ≠ root → ∃ u, parent v = some u
  parentIsNeighbor : ∀ v u, parent v = some u → G.Adj u v
  parentDecreasesDistance : ∀ v u, parent v = some u → G.dist root u + 1 = G.dist root v

/-- Parent selected by flooding, read when vertex `v` first becomes informed. -/
noncomputable def floodingParentAt {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (tieBreak : FloodingTieBreak G) (root v : V) : Option V :=
  (floodingStates (G := G) tieBreak root (G.dist root v) v).parent?

/-- A newly informed vertex's selected parent is one of the adjacent senders that was already
informed. -/
private theorem floodingRound_parent_neighbor {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (tieBreak : FloodingTieBreak G)
    (state : V → FloodingState V) (v u : V) (hstate : state v = .uninformed)
    (hparent : (floodingRound (G := G) tieBreak state v).parent? = some u) :
    G.Adj u v ∧ (state u).isSending := by
  classical
  let senders := floodingSenders (G := G) state v
  have hsenders : senders.Nonempty := by
    by_contra hnone
    have hresult : (floodingRound (G := G) tieBreak state v).parent? = none := by
      simp [floodingRound, hstate, senders, hnone, FloodingState.parent?]
    rw [hresult] at hparent
    cases hparent
  have hchoice : (tieBreak.choose v senders hsenders).1 = u := by
    have hsome : some (tieBreak.choose v senders hsenders).1 = some u := by
      simpa [floodingRound, hstate, senders, hsenders, FloodingState.parent?] using hparent
    exact Option.some.inj hsome
  have hmem : tieBreak.choose v senders hsenders ∈ senders :=
    tieBreak.choose_mem v senders hsenders
  rcases Finset.mem_filter.mp hmem with ⟨_, hinformed⟩
  have hadj : G.Adj v u := by
    simpa [hchoice] using (tieBreak.choose v senders hsenders).property
  have huSending : (state u).isSending := by simpa [hchoice] using hinformed
  exact ⟨hadj.symm, huSending⟩

/-- For every non-root vertex, flooding's first-informing parent is an adjacent vertex at
distance exactly one less from the root. -/
theorem flooding_parent_at_distance {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (tieBreak : FloodingTieBreak G)
    (hconn : G.Connected) (root : V) :
    ∀ v, v ≠ root →
      ∃ u, floodingParentAt (G := G) tieBreak root v = some u ∧ IsBFSParent G root v u := by
  intro v hv
  have hrootNe : root ≠ v := fun heq => hv heq.symm
  cases hd : G.dist root v with
  | zero =>
      have hzero := (hconn.dist_eq_zero_iff).mp hd
      exact (hv hzero.symm).elim
  | succ k =>
      have hprevNot : ¬(floodingStates (G := G) tieBreak root k v).isInformed := by
        intro hinformed
        have hdistLe :=
          (flooding_informed_iff_distance_le (G := G) tieBreak hconn root k v).mp hinformed
        omega
      have hprevUninformed : floodingStates (G := G) tieBreak root k v = .uninformed := by
        cases hstate : floodingStates (G := G) tieBreak root k v with
        | uninformed => rfl
        | informed parent =>
            have hinformed : (floodingStates (G := G) tieBreak root k v).isInformed := by
              simp [hstate, FloodingState.isInformed]
            exact (hprevNot hinformed).elim
      have hpred : G.dist root v ≤ k ∨
          ∃ u, G.Adj u v ∧ G.dist root u ≤ k := by
        apply (dist_le_succ_iff_neighbor hconn root v k).mp
        rw [hd]
      have hnotle : ¬ G.dist root v ≤ k := by omega
      obtain ⟨pred, hadj, hpredDist⟩ := hpred.resolve_left hnotle
      have hpredDistEq : G.dist root pred = k := by
        have huvDist : G.dist pred v = 1 := G.dist_eq_one_iff_adj.mpr hadj
        have htriangle : G.dist root v ≤ G.dist root pred + G.dist pred v :=
          hconn.dist_triangle
        rw [huvDist, hd] at htriangle
        omega
      have hpredSending : (floodingStates (G := G) tieBreak root k pred).isSending :=
        (flooding_sending_iff_distance_eq (G := G) tieBreak hconn root k pred).mpr hpredDistEq
      have hsenders : (floodingSenders (G := G)
          (floodingStates (G := G) tieBreak root k) v).Nonempty :=
        (floodingSenders_nonempty_iff (G := G) _ v).mpr ⟨pred, hadj, hpredSending⟩
      have hstepInformed :
          (floodingRound (G := G) tieBreak (floodingStates (G := G) tieBreak root k) v).isInformed := by
        change (floodingStates (G := G) tieBreak root (k + 1) v).isInformed
        exact (flooding_informed_iff_distance_le (G := G) tieBreak hconn root (k + 1) v).mpr
          (by rw [hd])
      have hstepParent :
          (floodingRound (G := G) tieBreak (floodingStates (G := G) tieBreak root k) v).parent? ≠ none := by
        simp [floodingRound, hprevUninformed, hsenders, FloodingState.parent?]
      cases hstep : floodingRound (G := G) tieBreak
          (floodingStates (G := G) tieBreak root k) v with
      | uninformed =>
          have : False := by simp [hstep, FloodingState.isInformed] at hstepInformed
          exact this.elim
      | informed parent =>
          cases parent with
          | none =>
              have hnone :
                  (floodingRound (G := G) tieBreak
                    (floodingStates (G := G) tieBreak root k) v).parent? = none := by
                simp [hstep, FloodingState.parent?]
              exact (hstepParent hnone).elim
          | some u =>
              have hparent :
                  (floodingRound (G := G) tieBreak
                    (floodingStates (G := G) tieBreak root k) v).parent? = some u := by
                simp [hstep, FloodingState.parent?]
              have hneighbor := floodingRound_parent_neighbor (G := G) tieBreak
                (floodingStates (G := G) tieBreak root k) v u hprevUninformed hparent
              have huInformed : (floodingStates (G := G) tieBreak root k u).isInformed := by
                cases hstateU : floodingStates (G := G) tieBreak root k u with
                | uninformed =>
                    have : False := by
                      simpa [hstateU, FloodingState.isSending] using hneighbor.2
                    exact this.elim
                | informed _ _ => exact trivial
              have huDistLe : G.dist root u ≤ k :=
                (flooding_informed_iff_distance_le (G := G) tieBreak hconn root k u).mp huInformed
              have huvDist : G.dist u v = 1 := G.dist_eq_one_iff_adj.mpr hneighbor.1
              have htriangle : G.dist root v ≤ G.dist root u + G.dist u v :=
                hconn.dist_triangle
              rw [huvDist, hd] at htriangle
              have hparentDist : G.dist root u + 1 = G.dist root v := by omega
              have hparentAt : floodingParentAt (G := G) tieBreak root v = some u := by
                unfold floodingParentAt
                rw [hd]
                change (floodingRound (G := G) tieBreak
                  (floodingStates (G := G) tieBreak root k) v).parent? = some u
                rw [hstep]
                rfl
              exact ⟨u, hparentAt, hneighbor.1, hparentDist⟩

/-- The parent map returned by flooding is a rooted shortest-path spanning tree. -/
noncomputable def floodingBFSTree {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (tieBreak : FloodingTieBreak G)
    (hconn : G.Connected) (root : V) : RootedBFSTree G root := by
  have hroot : floodingParentAt (G := G) tieBreak root root = none := by
    simp [floodingParentAt, floodingStates, FloodingState.parent?]
  refine
    { parent := floodingParentAt (G := G) tieBreak root
      rootHasNoParent := hroot
      everyOtherHasParent := ?_
      parentIsNeighbor := ?_
      parentDecreasesDistance := ?_ }
  · intro v hv
    obtain ⟨u, hu, _⟩ := flooding_parent_at_distance (G := G) tieBreak hconn root v hv
    exact ⟨u, hu⟩
  · intro v u hparent
    by_cases hv : v = root
    · subst v
      rw [hroot] at hparent
      cases hparent
    · obtain ⟨w, hw, htree⟩ := flooding_parent_at_distance (G := G) tieBreak hconn root v hv
      have hwu : w = u := Option.some.inj (hw.symm.trans hparent)
      subst w
      exact htree.1
  · intro v u hparent
    by_cases hv : v = root
    · subst v
      rw [hroot] at hparent
      cases hparent
    · obtain ⟨w, hw, htree⟩ := flooding_parent_at_distance (G := G) tieBreak hconn root v hv
      have hwu : w = u := Option.some.inj (hw.symm.trans hparent)
      subst w
      exact htree.2

/-- Total directed transmissions of flooding: each vertex broadcasts once on every incident
channel, so the count is the sum of the degrees. -/
def floodingMessageCount {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] : ℕ :=
  ∑ v : V, G.degree v

/-- Counting each undirected edge once at either endpoint gives the exact `2m` flooding
message bound. -/
theorem flooding_message_count_eq_twice_edges {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    floodingMessageCount (G := G) = 2 * G.edgeFinset.card := by
  simpa [floodingMessageCount] using G.sum_degrees_eq_twice_card_edges

/-- The finite graph's root eccentricity, the largest distance from the root to any
vertex. The connectedness hypothesis in applications ensures these graph distances are
ordinary finite shortest-path lengths. -/
noncomputable def RootEccentricity {V : Type u} [Fintype V] (G : SimpleGraph V) (root : V) : ℕ :=
  Finset.univ.sup (fun v => G.dist root v)

/-- Diameter of a finite graph, the largest graph distance between any ordered pair of
vertices. -/
noncomputable def GraphDiameter {V : Type u} [Fintype V] (G : SimpleGraph V) : ℕ :=
  Finset.univ.sup (fun u => Finset.univ.sup (fun v => G.dist u v))

/-- A root's eccentricity is bounded by the graph diameter. -/
theorem rootEccentricity_le_graphDiameter {V : Type u} [Fintype V]
    (G : SimpleGraph V) (root : V) : RootEccentricity G root ≤ GraphDiameter G := by
  unfold RootEccentricity GraphDiameter
  apply Finset.sup_le
  intro v hv
  exact (Finset.le_sup (f := fun w => G.dist root w) (Finset.mem_univ v)).trans
    (Finset.le_sup (f := fun u => Finset.univ.sup (fun w => G.dist u w))
      (Finset.mem_univ root))

/-- Flooding informs every vertex at its exact distance (hence all vertices by the root
eccentricity, which is at most the diameter), gives a rooted BFS parent tree, and sends at
most `2m` directed messages. -/
@[book_ref "dm-da-thm-flooding-bfs"]
theorem flooding_constructs_rooted_bfs_tree {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (tieBreak : FloodingTieBreak G)
    (hconn : G.Connected) (root : V) :
    (∀ v, (floodingStates (G := G) tieBreak root (G.dist root v) v).isInformed) ∧
      Nonempty (RootedBFSTree G root) ∧
      floodingMessageCount (G := G) ≤ 2 * G.edgeFinset.card := by
  refine ⟨?_, ⟨floodingBFSTree (G := G) tieBreak hconn root⟩, ?_⟩
  · intro v
    exact (flooding_informed_iff_distance_le (G := G) tieBreak hconn root
      (G.dist root v) v).mpr le_rfl
  · rw [flooding_message_count_eq_twice_edges]

end DiscreteMathematics.DistributedModels
