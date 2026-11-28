#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, recall, proof, proof-sketch, reference-note
#import "/notes/common/tables.typ": data-table

= Asynchronous Fault-Tolerant Distributed Computing and Distributed Topology <p12-note-async-bft-topology>

Core Chapters 10--12 study synchronous, fault-free distributed graph algorithms in the LOCAL and CONGEST models (#part-ref(<dm-da-chapter>, [Part XII Chapter 10]), #part-ref(<dm-sb-chapter>, [Chapter 11]), #part-ref(<dm-lb-chapter>, [Chapter 12])). Removing global clocks and allowing processes to crash or behave adversarially transforms distributed computing from a complexity theory of locality into a computability theory of coordination. Four landmark pillars structure this landscape: Herlihy's wait-free consensus hierarchy for linearizable shared objects, the Fischer--Lynch--Paterson (FLP) impossibility of asynchronous crash-tolerant consensus, Pease--Shostak--Lamport and partial-synchrony Byzantine fault tolerance (BFT), and the Herlihy--Shavit topological characterization of wait-free computability via simplicial complexes (#part-ref(<co4-unit-homology>, [Part V Chapter 4])).

== Asynchronous Models, Linearizability, and Consensus Numbers <p12-adt-sec-consensus-hierarchy>

#definition("Asynchronous message-passing and wait-free shared memory")[
  Let $P = {p_0, dots, p_(n - 1)}$ be a finite set of $n >= 2$ deterministic state machines (processes) with initial inputs and write-once output registers.
  + *(Asynchronous message-passing)* Processes communicate over a complete network via an unbounded message buffer $M$, initially empty (independent of inputs) and modeled as a multiset of in-flight pairs $(p, m)$. In each atomic step, an adversarial scheduler picks a process $p in P$ and delivers either a pending message $(p, m) in M$ (removing one copy from $M$) or the null event $bot$; $p$ updates its local state deterministically and enqueues a finite multiset of outgoing messages into $M$. An infinite execution is *admissible* with crashed set $F subset.eq P$ if every $p in F$ takes only finitely many steps, every $p in P without F$ takes infinitely many steps, and every message sent to any $p in P without F$ is eventually delivered.
  + *(Wait-free shared memory)* Each process initially holds only its own private input, while all shared sequential objects start in a fixed input-independent state. Processes communicate exclusively by invoking wait-free linearizable (atomic) operations on shared objects, in particular atomic read/write registers supporting `read()` and `write(v)`. A shared-memory protocol is *wait-free* if every non-faulty process terminates in a finite number of its own steps regardless of the interleaving, delays, or crash failures of the remaining $n - 1$ processes.
] <p12-adt-def-models>

#definition("Herlihy\u{2013}Wing linearizability, consensus, and consensus numbers")[
  + *(Linearizability)* A finite concurrent *history* $H$ over a shared object $X$ is a finite sequence of invocation events $op("inv")(e)$ and response events $op("res")(e)$ tagged by process ID. Write $e_1 <_H e_2$ if $op("res")(e_1)$ precedes $op("inv")(e_2)$ in $H$. History $H$ is *linearizable* (with respect to the sequential specification of $X$) if $H$ can be extended to a finite history $H'$ by appending matching responses to some subset of pending invocations and dropping the remaining pending invocations, such that $H'$ is equivalent (per-process identical) to a valid sequential history $S$ of $X$ satisfying $e_1 <_H e_2 => e_1 <_S e_2$. An infinite history is linearizable if every finite prefix admits such a completion (equivalently, each completed and each retained pending operation takes effect atomically at a single *linearization point* between its invocation and response).
  + *(Consensus)* Each process $p_i$ begins with an input $v_i in V$ (for binary consensus, $V = {0, 1}$) and must irreversibly write an output $w_i in V$ satisfying:
    - *Agreement:* no two non-faulty processes decide different values;
    - *Validity:* every decided value equals the input of some process;
    - *Termination:* every non-faulty process eventually decides (in finitely many of its own steps for wait-free shared memory).
  + *(Consensus number)* The *consensus number* $op("cn")(T) in NN_(>= 1) union {infinity}$ of a sequential object type $T$ is the largest $n$ such that $n$-process wait-free binary consensus is solvable using any finite collection of wait-free linearizable (atomic) instances of $T$ together with atomic read/write registers (or $infinity$ if solvable for every $n >= 1$).
] <p12-adt-def-linearizability-consensus>

Linearizability is *local* (composable): a concurrent history over a collection of objects is linearizable if and only if its restriction to each individual object is linearizable. Because linearizability alone is a safety property (a blocking linearizable object need not terminate), wait-free protocols require *wait-free linearizable* (atomic) objects; by locality, such protocols may be analyzed in the *atomic-step* model where each operation executes instantaneously at its linearization point.

#key-idea[
  To prove that $n$-process wait-free consensus is impossible from an object type $T$, associate to every reachable configuration $C$ the set $V(C) subset.eq {0, 1}$ of decisions reachable from $C$. Call $C$ *$v$-valent* if $V(C) = {v}$ ($v in {0, 1}$), *univalent* if $|V(C)| = 1$, and *bivalent* if $V(C) = {0, 1}$. Wait-freedom prevents an infinite bivalent execution, forcing every bivalent initial configuration to reach a *critical* bivalent configuration $C^*$ from which every single process step enters a univalent configuration. Comparing two oppositely valent atomic steps from $C^*$ then forces an indistinguishability contradiction.
] <p12-adt-ki-bivalency>

#theorem("Atomic read/write registers have consensus number 1")[
  No deterministic wait-free protocol solves binary consensus for $n >= 2$ processes using only atomic read/write registers; that is, $op("cn")("Register") = 1$.
] <p12-adt-thm-rw-cn1>

#proof[
  Given an $n$-process wait-free binary consensus protocol, we obtain a $2$-process protocol for $p_0, p_1$ by fixing the inputs of the $n - 2$ silent processes $p_2, dots, p_(n - 1)$ to duplicate $p_0$'s input $v_0$ and scheduling only $p_0, p_1$; the set of all $n$ inputs equals ${v_0, v_1}$, so validity is preserved. It therefore suffices to assume $n = 2$ with processes $p_0, p_1$.

  *Step 1: An initial bivalent configuration exists.* Let $C_(00), C_(11), C_(01)$ be the initial configurations with input pairs $(0, 0)$, $(1, 1)$, and $(0, 1)$. In a $p_0$-solo execution from $C_(01)$, process $p_0$ cannot distinguish $C_(01)$ from $C_(00)$; by wait-freedom and validity on $C_(00)$, $p_0$ must decide $0$ in finitely many steps. Symmetrically, a $p_1$-solo execution from $C_(01)$ is indistinguishable to $p_1$ from $C_(11)$, forcing $p_1$ to decide $1$. Hence $V(C_(01)) = {0, 1}$, so $C_(01)$ is bivalent.

  *Step 2: A critical configuration exists.* Starting from $C_(01)$, repeatedly advance by a single step of whichever process keeps the configuration bivalent. This process must terminate in finitely many steps: otherwise it constructs an infinite execution in which at least one process $p_i$ takes infinitely many steps while every configuration stays bivalent (hence undecided), contradicting wait-freedom. Therefore there exists a reachable bivalent configuration $C^*$ such that both $p_0(C^*)$ and $p_1(C^*)$ are univalent. Since $C^*$ is bivalent, their valences must differ; without loss of generality, $p_0(C^*)$ is $0$-valent and $p_1(C^*)$ is $1$-valent.

  *Step 3: Case analysis on the poised operations $e_0$ of $p_0$ and $e_1$ of $p_1$ at $C^*$.*
  + *Disjoint registers:* If $e_0$ and $e_1$ access distinct registers $r_0 != r_1$, then the operations commute and $p_1(p_0(C^*)) = p_0(p_1(C^*))$. This is impossible because $p_1(p_0(C^*))$ is $0$-valent while $p_0(p_1(C^*))$ is $1$-valent.
  + *Same register $r$, at least one read:* Suppose $e_0$ reads $r$. Applying $e_0$ changes neither any register nor $p_1$'s local state, so $p_1(p_0(C^*))$ and $p_1(C^*)$ have identical register contents and identical local state for $p_1$. A $p_1$-solo run from $p_1(p_0(C^*))$ must therefore execute the exact same steps and decide the same value $1$ as a $p_1$-solo run from $p_1(C^*)$, contradicting the $0$-valence of $p_0(C^*)$. The case where $e_1$ reads $r$ is symmetric.
  + *Same register $r$, both writes:* In $p_1(p_0(C^*))$, $p_1$'s write to $r$ immediately overwrites $p_0$'s write. Hence all registers and $p_1$'s local state are identical in $p_1(p_0(C^*))$ and $p_1(C^*)$. Running $p_1$ solo from both configurations forces $p_1(p_0(C^*))$ to decide $1$, again contradicting $0$-valence of $p_0(C^*)$.

  Every case yields a contradiction, so no wait-free $2$-process register consensus protocol exists.
] <p12-adt-proof-rw-cn1>

#proposition("Herlihy's consensus hierarchy: queues, stacks, and compare-and-swap")[
  In the wait-free shared-memory model with atomic read/write registers:
  + Wait-free linearizable unbounded total FIFO queues (supporting only `enq(x)` with a fixed acknowledgment and `deq()` returning the front item or a distinguished empty sentinel $bot$) and LIFO stacks (supporting only `push(x)` with a fixed acknowledgment and `pop()` returning the top item or $bot$) both have consensus number $2$. (Adding extra operations can raise the consensus number: an initially empty FIFO queue with `peek()` solves $n$-process consensus via `enq(v_i)` followed by `peek()`.)
  + Wait-free linearizable compare-and-swap (`CAS`) objects have consensus number $infinity$.
] <p12-adt-prop-herlihy-hierarchy>

#proof[
  *Lower bounds for queues and stacks ($op("cn") >= 2$).* For $2$ processes $p_0, p_1$, equip the protocol with SWMR registers `propose[0]`, `propose[1]` and a shared FIFO queue $Q$ initialized with `["WIN", "LOSE"]` (or a LIFO stack $S$ with `"WIN"` pushed above `"LOSE"`). Process $p_i$ writes its input $v_i$ to `propose[i]` and calls `Q.deq()` (resp. `S.pop()`). If it receives `"WIN"`, it decides $v_i$; if it receives `"LOSE"`, it reads and decides `propose[1 - i]`. By wait-free linearizability, at most one `deq()`/`pop()` linearizes as removing `"WIN"`, and no process can receive `"LOSE"` unless the other process $p_w$ has already linearized its `deq()`/`pop()` removing `"WIN"`---which by program order occurs only after $p_w$ completes its write `propose[w] := v_w`. Thus agreement, validity, and wait-free termination hold in at most $3$ shared-memory operations ($2$ for the winner, $3$ for the loser).

  *Lower bound for `CAS` ($op("cn") = infinity$).* Initialize a `CAS` register $R := bot$. Each of $n$ processes $p_i$ invokes `prev := R.CAS(bot, v_i)`, which atomically sets $R := v_i$ if $R = bot$ and returns the previous value of $R$. If `prev = bot`, $p_i$ decides $v_i$; otherwise $p_i$ decides `prev`. By wait-free linearizability, the first linearized `CAS` transitions $R$ from $bot$ to some $v_w != bot$ (returning $bot$), and every subsequent `CAS` fails and returns $v_w$. This solves $n$-process wait-free consensus for every $n >= 1$.

  *Upper bound for queues ($op("cn")("Queue") <= 2$).* Suppose for contradiction a $3$-process wait-free consensus protocol exists for $p_0, p_1, p_2$ using FIFO queues and atomic registers. Exactly as in @p12-adt-thm-rw-cn1, reach a critical bivalent configuration $C^*$ where every process's next step leads to a univalent configuration. Since $C^*$ is bivalent, two processes (say $p_0, p_1$) have oppositely valent next steps: $p_0(C^*)$ is $0$-valent and $p_1(C^*)$ is $1$-valent. By the case analysis of @p12-adt-thm-rw-cn1, the poised steps $e_0, e_1$ must access the same FIFO queue $Q$.
  - *Both `deq`:* Whether $Q$ has $0$, $1$, or $>= 2$ elements, executing $e_0 e_1$ and $e_1 e_0$ removes the same multiset of front elements from $Q$, leaving all shared objects and $p_2$'s local state identical in $p_1(p_0(C^*))$ and $p_0(p_1(C^*))$. A $p_2$-solo run decides the same value from both, contradicting opposite valences.
  - *One `enq(x)` ($e_0$) and one `deq` ($e_1$):* If $Q$ is nonempty in $C^*$, `enq(x)` appends to the tail while `deq` removes from the head, so $e_0$ and $e_1$ commute ($p_1(p_0(C^*)) = p_0(p_1(C^*))$), contradiction. If $Q$ is empty in $C^*$, then $e_1$ returns $bot$ and leaves $Q$ empty, so $p_0(C^*)$ ($0$-valent) and $p_0(p_1(C^*))$ ($1$-valent) have identical queue $[x]$, identical registers, and identical $p_2$ state; a $p_2$-solo run gives a contradiction.
  - *Both `enq`:* Let $e_0 = op("enq")(x_0)$ and $e_1 = op("enq")(x_1)$, and suppose $Q$ contains $k >= 0$ items in $C^*$. In $D_0 := p_1(p_0(C^*))$ ($0$-valent), the queue ends with $x_0$ followed by $x_1$; in $D_1 := p_0(p_1(C^*))$ ($1$-valent), it ends with $x_1$ followed by $x_0$. Run $p_0$ solo simultaneously from $D_0$ and $D_1$ until $p_0$ either terminates or is poised to dequeue the $(k + 1)$-st item of $Q$. Before that dequeue, $p_0$ sees identical responses on all objects in both runs (any items $p_0$ enqueues onto $Q$ land behind $x_0, x_1$). If $p_0$ terminated first, it would decide identically in $D_0$ and $D_1$, impossible. Hence wait-freedom yields a finite prefix $alpha$ reaching $alpha(D_0)$ and $alpha(D_1)$ where all $k$ initial items have been removed, $x_0$ (resp. $x_1$) sits at the head of $Q$, and $p_0$ is poised to call `Q.deq()`. Now run $p_1$ solo from $alpha(D_0)$ and $alpha(D_1)$ until $p_1$ either terminates (contradiction, since $p_1$ cannot distinguish them prior to calling `Q.deq()`) or is poised to call `Q.deq()`, yielding a finite prefix $beta$. Executing $p_0$'s poised `deq()` followed by $p_1$'s poised `deq()` removes both $x_0$ and $x_1$ in both $beta(alpha(D_0))$ and $beta(alpha(D_1))$, leaving identical queue contents, identical registers, and identical $p_2$ state. Running $p_2$ solo from both produces the same decision, contradicting that one is $0$-valent and the other is $1$-valent.

  *Upper bound for stacks ($op("cn")("Stack") <= 2$).* At a critical configuration $C^*$ where $e_0$ ($0$-valent) and $e_1$ ($1$-valent) access the same LIFO stack $S$:
  - *Both `pop`:* $p_1(p_0(C^*))$ and $p_0(p_1(C^*))$ leave the exact same remaining stack and registers; running $p_2$ solo gives a contradiction.
  - *Both `push`:* Let $e_0 = op("push")(x_0)$ and $e_1 = op("push")(x_1)$, so $S$ begins with $[x_1, x_0, R]$ in $D_0 := p_1(p_0(C^*))$ and $[x_0, x_1, R]$ in $D_1 := p_0(p_1(C^*))$. Running $p_0$ solo until poised to pop below its own balanced pushes reaches $[x_1, x_0, R]$ vs $[x_0, x_1, R]$ (else $p_0$ terminates identically); running $p_1$ solo until poised to pop below its own pushes preserves those top two items; executing $p_0$'s poised `pop()` then $p_1$'s poised `pop()` leaves $S = [R]$ and identical states for $p_2$ in both runs, contradicting a $p_2$-solo run.
  - *One `push(x_0)` ($e_0$) and one `pop` ($e_1$):* If $S$ is empty in $C^*$, then $p_0(C^*)$ and $p_0(p_1(C^*))$ both have $S = [x_0]$ and agree on all other objects and $p_2$'s state, contradicting a $p_2$-solo run. If $S = [y, R]$ is nonempty in $C^*$, compare $A := p_0(C^*)$ ($0$-valent, $S = [x_0, y, R]$) and $E := p_0(p_1(C^*))$ ($1$-valent, $S = [x_0, R]$). In $A$ and $E$, $p_0$, $p_2$, and every other shared object have identical states; only the item $y$ below $x_0$ differs. Run $p_0$ solo from $A$ and $E$, tracking the number $h >= 0$ of stack elements strictly above $y$ (resp. $R$), starting from $h = 1$. While $p_0$ does not invoke `pop()` at $h = 0$, both runs are indistinguishable to $p_0$; by wait-freedom and opposite valences, $p_0$ must reach configurations $A'$ ($S = [y, R]$) and $E'$ ($S = [R]$) poised to execute a `pop()` step $e'_0$ on $S$. Applying $e'_0$ only in $A'$ yields $A'' := e'_0(A')$ ($0$-valent) with $S = [R]$, agreeing with $E'$ ($1$-valent) on every shared object and on $p_2$'s local state. Running $p_2$ solo from $A''$ and $E'$ forces identical decisions, contradiction.
] <p12-adt-proof-herlihy-hierarchy>

#data-table(
  header: ([Consensus number], [Canonical linearizable object types], [Wait-free synchronization power]),
  columns: (auto, 1fr, 1.1fr),
  (
    ([$1$], [Atomic read/write registers, atomic snapshots], [Cannot solve $2$-process consensus (@p12-adt-thm-rw-cn1)]),
    ([$2$], [FIFO queues, LIFO stacks, `test-and-set`, `fetch-and-add`, `swap`], [Universal for $2$ processes; cannot solve $3$-process consensus (@p12-adt-prop-herlihy-hierarchy)]),
    ([$2 m - 2$], [Atomic $m$-register assignment ($m >= 2$)], [Exact intermediate levels of Herlihy's hierarchy]),
    ([$infinity$], [`compare-and-swap` (`CAS`), `load-linked/store-conditional` (`LL/SC`)], [Universal for any finite number $n$ of processes]),
  ),
)

#remark("Herlihy's universality theorem")[
  The consensus hierarchy classifies *all* total deterministic sequential data types: Herlihy proved that any type $T$ with $op("cn")(T) >= n$ is *universal* for $n$ processes---that is, wait-free linearizable instances of $T$ and atomic registers implement a wait-free linearizable version of *every* deterministic sequential object whose operations are total and terminating. The universal construction stores the object's sequential log as a linked list of invocations and uses one $n$-process consensus object per log slot to decide which pending operation appends next, together with a round-robin *helping* array so every announced operation is appended to the log within at most $n$ consensus slots (total elementary step cost also includes scanning the announce array and replaying the log prefix).
] <p12-adt-rem-universality>

== The Fischer--Lynch--Paterson (FLP) Impossibility Theorem <p12-adt-sec-flp>

The wait-free shared-memory bound of @p12-adt-thm-rw-cn1 tolerates $n - 1$ crash faults. In asynchronous message passing, the barrier is far more severe: even a *single* unannounced crash fault renders deterministic consensus impossible.

#definition("Configurations, schedules, and 1-resilient consensus")[
  Fix a deterministic asynchronous message-passing protocol for $n >= 2$ processes $P = {p_0, dots, p_(n - 1)}$ solving binary consensus. A *configuration* $C$ specifies the local state of every $p in P$ (including its write-once decision register $y_p in {bot, 0, 1}$) together with the message buffer $M$. An *event* $e = (p, m)$ with $m in cal(M) union {bot}$ is *applicable* to $C$ if $m = bot$ or $(p, m) in M$, producing $e(C)$. A *schedule* $sigma = e_1 e_2 dots$ is a finite or infinite sequence of applicable events. For any configuration $C$, let $V(C) subset.eq {0, 1}$ be the set of values decided in configurations reachable from $C$. A protocol is *1-resilient* if it satisfies agreement, validity, and termination in every admissible execution with at most one crashed process (in particular, $V(C) != emptyset$ for every reachable $C$, since $C$ can always be extended to a crash-free admissible execution).
] <p12-adt-def-flp-model>

#lemma("Commutativity of disjoint schedules")[
  Suppose finite schedules $sigma_1$ and $sigma_2$ are both applicable to a configuration $C$ and involve disjoint sets of processes. Then $sigma_2$ is applicable to $sigma_1(C)$, $sigma_1$ is applicable to $sigma_2(C)$, and $sigma_2(sigma_1(C)) = sigma_1(sigma_2(C))$.
] <p12-adt-lem-commutativity>

#proof[
  Proceed by induction on $|sigma_1| + |sigma_2|$. For two single events $e_1 = (p_1, m_1)$ and $e_2 = (p_2, m_2)$ with $p_1 != p_2$, applying $e_1$ neither modifies $p_2$'s local state nor removes any message addressed to $p_2$ from the multiset $M$, so $e_2$ remains applicable to $e_1(C)$ and executes the exact same local transition. Because multiset addition and disjoint-message removal commute, the resulting message buffers and process states in $e_2(e_1(C))$ and $e_1(e_2(C))$ are identical. Inducting over the length of $sigma_1$ and $sigma_2$ completes the proof.
] <p12-adt-proof-commutativity>

#lemma("Existence of an initial bivalent configuration")[
  Every deterministic $1$-resilient asynchronous binary consensus protocol for $n >= 2$ processes possesses a bivalent initial configuration.
] <p12-adt-lem-flp-initial>

#proof[
  Suppose for contradiction that every initial configuration is univalent. By validity, the all-$0$ initial configuration is $0$-valent and the all-$1$ initial configuration is $1$-valent. Call two initial configurations *adjacent* if they differ in the input of exactly one process. Walking from $(0, dots, 0)$ to $(1, dots, 1)$ by flipping one input bit at a time produces two adjacent initial configurations $I_0$ ($0$-valent) and $I_1$ ($1$-valent) differing only in the input of some process $p$.

  Consider an admissible execution starting from $I_0$ in which $p$ takes no steps (i.e., $p$ crashes initially). By $1$-resilience, some finite prefix $sigma$ of this execution reaches a decision, which must be $0$ because $I_0$ is $0$-valent. Since $p$ does not appear in $sigma$ and $I_0, I_1$ agree on all processes in $P without {p}$ (and both have empty message buffers), $sigma$ is also applicable to $I_1$ and causes the same process in $P without {p}$ to decide $0$ in $sigma(I_1)$, contradicting that $I_1$ is $1$-valent.
] <p12-adt-proof-flp-initial>

#lemma("Bivalence preservation lemma")[
  Let $C$ be a bivalent configuration of a $1$-resilient protocol and let $e = (p, m)$ be an event applicable to $C$. Let $cal(C)$ be the set of configurations reachable from $C$ via finite schedules not containing $e$, and let $cal(D) := {e(C') : C' in cal(C)}$. Then $cal(D)$ contains a bivalent configuration.
] <p12-adt-lem-flp-preservation>

#proof[
  Note first that $e$ is applicable to every $C' in cal(C)$, because no step in $cal(C)$ removes the message $(p, m)$ from the buffer. Assume for contradiction that every configuration in $cal(D)$ is univalent.

  *Step 1: $cal(D)$ contains both a $0$-valent and a $1$-valent configuration.* Since $C$ is bivalent, for each $i in {0, 1}$ there exists a reachable $i$-valent configuration $E_i$ attained from $C$ by some finite schedule $tau_i$. If $e$ does not occur in $tau_i$, then $E_i in cal(C)$ and $e(E_i) in cal(D)$ is reachable from $E_i$, hence $i$-valent. If $e$ does occur in $tau_i$, let $F_i$ be the configuration immediately after the first occurrence of $e$ along $tau_i$; then $F_i in cal(D)$ and $E_i$ is reachable from $F_i$, so $i in V(F_i)$, forcing $F_i$ to be $i$-valent by univalence of $cal(D)$.

  *Step 2: Adjacent configurations in $cal(C)$ with oppositely valent $e$-images.* Every $C' in cal(C)$ is connected to $C$ by a finite sequence of single-event steps inside $cal(C)$. Walking from $C$ to a configuration in $cal(C)$ whose $e$-image has the opposite valence of $e(C)$ yields a step $C_0 ->^(e') C_1$ inside $cal(C)$ with $e' = (p', m') != e$ such that $D_0 := e(C_0)$ and $D_1 := e(C_1)$ have opposite valences; without loss of generality, $D_0$ is $0$-valent and $D_1$ is $1$-valent.

  *Step 3: Case analysis on $p'$ vs. $p$.*
  + *Case $p' != p$:* By @p12-adt-lem-commutativity, $D_1 = e(e'(C_0)) = e'(e(C_0)) = e'(D_0)$, so $D_1$ is reachable from $D_0$, contradicting that $D_0$ is $0$-valent and $D_1$ is $1$-valent.
  + *Case $p' = p$:* Consider an admissible execution from $C_0$ in which process $p$ takes no steps (crashing at $C_0$). By $1$-resilience, some finite deciding prefix $sigma$ (not involving $p$) reaches a configuration $A := sigma(C_0)$ with some decision value $v in {0, 1}$. Because $sigma$ is disjoint from ${p}$, @p12-adt-lem-commutativity applies to both $(sigma, e)$ and $(sigma, e' e)$ starting from $C_0$: $sigma$ is applicable to $D_0 = e(C_0)$ with $sigma(D_0) = e(A)$, and $sigma$ is applicable to $D_1 = e(e'(C_0))$ with $sigma(D_1) = e(e'(A))$. Since $A$ already carries decision $v$, both $e(A)$ and $e(e'(A))$ carry decision $v$. Hence $v in V(D_0) = {0}$ and $v in V(D_1) = {1}$, yielding $0 = v = 1$, a contradiction.
] <p12-adt-proof-flp-preservation>

#theorem("Fischer\u{2013}Lynch\u{2013}Paterson (FLP) impossibility theorem")[
  No deterministic asynchronous message-passing protocol for $n >= 2$ processes solves binary consensus in the presence of even a single unannounced crash failure.
] <p12-adt-thm-flp>

#proof[
  Assume for contradiction that a $1$-resilient protocol exists. By @p12-adt-lem-flp-initial, pick a bivalent initial configuration $C_0$. Maintain a FIFO queue ordering all processes $(p_0, dots, p_(n - 1))$, and build an infinite sequence of bivalent configurations $C_0, C_1, C_2, dots$ in stages.

  At stage $k >= 0$, dequeue the front process $p$. Maintaining an external per-recipient FIFO list of pending message occurrences ordered by the step at which each occurrence was enqueued into $M$, let $e_k = (p, m)$ deliver the oldest pending message occurrence addressed to $p$ if one exists in $C_k$; otherwise let $e_k = (p, bot)$. By @p12-adt-lem-flp-preservation, there exists a finite schedule $sigma_k$ applicable to $C_k$ (not containing $e_k$) such that $C_(k + 1) := e_k(sigma_k(C_k))$ is bivalent. Re-enqueue $p$ at the back of the queue and advance to stage $k + 1$.

  Concatenating the finite schedules $sigma_0 e_0 sigma_1 e_1 dots$ yields an infinite execution in which *no* process crashes: every process visits the front of the queue every $n$ stages and therefore takes infinitely many steps. Moreover, any message addressed to $p$ that is enqueued at some stage has only finitely many older messages ahead of it for $p$, so it is delivered within finitely many visits of $p$ to the front of the queue. Thus the execution is admissible (indeed crash-free), yet every configuration $C_k$ is bivalent and therefore undecided, contradicting $1$-resilience.
] <p12-adt-proof-flp>

#remark("Circumventing FLP")[
  The FLP obstruction depends simultaneously on determinism, complete asynchrony, and consensus's strict termination requirement. Three classical relaxations restore solvability under appropriate fault-resilience thresholds: (1) *randomization* (Ben-Or's protocol for $f < n slash 2$ against schedulers that cannot predict future independent coin flips, and Rabin's common-coin protocol for $f < n slash 2$, achieve agreement and validity always and terminate with probability $1$); (2) *unreliable failure detectors* (Chandra--Hadzilacos--Toueg proved that for $f < n slash 2$, the eventually weak failure detector $diamond.stroked cal(W)$ is the weakest oracle enabling crash-tolerant consensus); and (3) *partial synchrony* (Section 3 below), which restores deterministic termination once network delays stabilize provided $f < n slash 2$ for crash faults (or $f < n slash 3$ for Byzantine faults).
] <p12-adt-rem-circumvent-flp>

== Byzantine Fault Tolerance and Partial Synchrony <p12-adt-sec-bft>

Crash failures are benign: a faulty process simply stops taking steps. Under *Byzantine* failures, up to $f$ faulty processes may deviate arbitrarily, collude, and send contradictory messages to different honest peers.

#definition("Byzantine failure model and Byzantine consensus")[
  Let $P$ be a set of $n$ processes, of which an unknown subset $F subset.eq P$ with $|F| <= f$ is *Byzantine* and $P without F$ is *honest*. Point-to-point channels authenticate the direct sender of each link message. A protocol solves *Byzantine consensus* (with strong validity) if in every admissible execution:
  + *Agreement:* all honest processes decide the same value;
  + *Validity:* if all honest processes have the same input $v$, then every honest process decides $v$;
  + *Termination:* every honest process eventually decides.
  In the *oral-message* (unauthenticated) setting, processes have no cryptographic digital signatures, so a Byzantine process may fabricate any claim about what a third party previously sent it.
] <p12-adt-def-byzantine>

#theorem([Pease--Shostak--Lamport impossibility bound ($n >= 3 f + 1$)])[
  In the oral-message model---even with perfectly synchronous rounds---no deterministic protocol solves Byzantine consensus (over an input domain of size $|V| >= 2$) for $n >= 2$ processes when $n <= 3 f$ and $f >= 1$.
] <p12-adt-thm-psl>

#proof[
  We first handle $n = 2, f >= 1$. Consider honest $A$ with input $0$ and honest $B$ with input $1$. Honest $A$ cannot distinguish this execution from one where $B$ is Byzantine with actual input $1$ but simulates an honest $B$ with input $0$; validity forces $A$ to decide $0$. Symmetrically, $B$ is forced to decide $1$, violating agreement.

  *Part 1: The base case $n = 3, f = 1$ via a hexagonal ring.* Suppose for contradiction that a synchronous protocol $Pi$ solves Byzantine consensus for three processes $A, B, C$ with $f = 1$. Construct a fault-free $6$-vertex synchronous ring $H$ with cyclic edge order
  $
    A_0 - B_0 - C_0 - A_1 - B_1 - C_1 - A_0,
  $
  where each vertex $X_b$ ($X in {A, B, C}, b in {0, 1}$) executes the exact local code of $X$ in $Pi$ with input $b$, mapping its two incident ring ports to the two neighbors of $X$ in the triangle $K_3$. Notice that every vertex of type $X$ has one neighbor of each of the other two types: $A_0$ touches $(B_0, C_1)$, $B_0$ touches $(A_0, C_0)$, $C_0$ touches $(B_0, A_1)$, $A_1$ touches $(C_0, B_1)$, $B_1$ touches $(A_1, C_1)$, and $C_1$ touches $(B_1, A_0)$. Because $H$ is finite and $Pi$ is deterministic, $H$ produces a unique synchronous execution.

  Now project $H$ onto three valid $3$-process executions of $Pi$, each with at most one Byzantine process:
  + *Scenario 1 (honest $B, C$ with inputs $(0, 0)$, Byzantine $A$):* Have Byzantine $A$ internally simulate the $4$-vertex path $A_0 - C_1 - B_1 - A_1$, exchanging $A_0$'s messages on link $(A, B)$ and $A_1$'s messages on link $(A, C)$. Then the local views of honest $(B, C)$ are round-by-round identical to those of $(B_0, C_0)$ in $H$. By validity and termination of $Pi$, $C_0$ must decide $0$ in $H$.
  + *Scenario 2 (honest $A, B$ with inputs $(1, 1)$, Byzantine $C$):* Have Byzantine $C$ simulate the $4$-vertex path $C_0 - B_0 - A_0 - C_1$, interacting with $A$ as $C_0$ and with $B$ as $C_1$. Then the views of honest $(A, B)$ match $(A_1, B_1)$ in $H$. By validity and termination, $A_1$ must decide $1$ in $H$.
  + *Scenario 3 (honest $C, A$ with inputs $(0, 1)$, Byzantine $B$):* Have Byzantine $B$ simulate $B_0 - A_0 - C_1 - B_1$, interacting with $C$ as $B_0$ and with $A$ as $B_1$. Then the views of honest $(C, A)$ match $(C_0, A_1)$ in $H$. By agreement of $Pi$, $C_0$ and $A_1$ must decide the same value in $H$.

  Scenarios 1--3 force $0 = op("dec")(C_0) = op("dec")(A_1) = 1$, a contradiction.

  *Part 2: Reduction from general $3 <= n <= 3 f$ to $n = 3, f = 1$.* Suppose a protocol $Pi_n$ solves Byzantine consensus for $n$ processes ($3 <= n <= 3 f$) tolerating $f$ faults. Partition the $n$ processes into three nonempty disjoint blocks $V_A, V_B, V_C$, each of cardinality at most $f$. Define a $3$-process protocol $Pi_3$ for $A, B, C$: each virtual process $X in {A, B, C}$ initializes all processes in $V_X$ with $X$'s input, executes intra-block communication locally, relays inter-block messages over its point-to-point links, and outputs the common decision of its simulated block. If at most one of $A, B, C$ is Byzantine in $Pi_3$, then at most $max(|V_A|, |V_B|, |V_C|) <= f$ simulated processes in $Pi_n$ behave faultily. Consequently $Pi_n$'s agreement, validity, and termination imply that $Pi_3$ solves $3$-process Byzantine consensus with $f = 1$, contradicting Part 1.
] <p12-adt-proof-psl>

Unforgeable end-to-end digital signatures on initial inputs and forwarded payloads invalidate Scenario 3 of @p12-adt-thm-psl in *synchronous* networks (Byzantine $B$ would have to forge an authentic signature of $A$ on input $0$ for $A_0$ or of $C$ on input $1$ for $C_1$, whereas real $A = A_1$ only signs input $1$ and real $C = C_0$ only signs input $0$), permitting synchronous Byzantine broadcast for any $f < n$. However, as soon as synchrony is weakened to *partial synchrony*, the $n >= 3 f + 1$ barrier returns unconditionally, even with ideal cryptographic signatures.

#definition("Dwork\u{2013}Lynch\u{2013}Stockmeyer partial synchrony (GST model)")[
  In the *partial synchrony* model, there is a known delay bound $Delta > 0$ and an *unknown* finite *Global Stabilization Time* $op("GST") >= 0$ that may vary across executions. Before $op("GST")$, messages may be arbitrarily delayed or reordered (asynchronous period). After $op("GST")$, every message sent between honest processes at time $t$ is delivered by time $max(t, op("GST")) + Delta$. A partially synchronous consensus protocol must satisfy *safety* (agreement and validity) in every execution regardless of $op("GST")$, and *liveness* (termination) in every execution with finite $op("GST")$.
] <p12-adt-def-partial-sync>

#proposition("Partial-synchrony threshold and Byzantine quorum intersection")[
  Consider $n >= 2$ processes with up to $f >= 1$ Byzantine faults and input domain $|V| >= 2$ in the partial synchrony model.
  + *(Threshold with signatures)* No deterministic protocol solves Byzantine consensus under partial synchrony if $n <= 3 f$, even with unforgeable digital signatures.
  + *(Quorum intersection)* Let $n >= 3 f + 1$ and define a *quorum* to be any subset $Q subset.eq P$ of size $|Q| >= n - f$. Then the honest processes always contain a quorum (ensuring availability), and every two quorums $Q_1, Q_2$ satisfy
    $
      |Q_1 inter Q_2| >= n - 2 f >= f + 1,
    $
    so $Q_1 inter Q_2$ contains at least one honest process.
] <p12-adt-prop-quorum>

#proof[
  *Part 1:* Assume $n <= 3 f$ and partition $P = A union B union C$ into disjoint sets with $1 <= |A|, |B| <= f$ and $|C| <= f$. Consider three executions:
  - In $E_0$, $A union C$ are honest with input $0$, $B$ is Byzantine and completely silent, and $op("GST") = 0$. By validity and termination, every process in $A$ decides $0$ by some finite time $T_0$.
  - In $E_1$, $B union C$ are honest with input $1$, $A$ is Byzantine and silent, and $op("GST") = 0$. Every process in $B$ decides $1$ by some finite time $T_1$.
  - In $E_2$, $A$ (input $0$) and $B$ (input $1$) are honest, $C$ is Byzantine, and $op("GST") > max(T_0, T_1)$. All messages between $A$ and $B$ are delayed until after $op("GST")$, while Byzantine $C$ runs two independent honest simulations in parallel: interacting with $A$ exactly as in $E_0$ and with $B$ exactly as in $E_1$ (no signatures of $A$ or $B$ ever need to be forged). Up to time $max(T_0, T_1)$, $A$ cannot distinguish $E_2$ from $E_0$ and $B$ cannot distinguish $E_2$ from $E_1$, so $A$ decides $0$ while $B$ decides $1$, violating agreement.

  *Part 2:* Since $|F| <= f$, the honest set $P without F$ has size $>= n - f$ and is itself a quorum. For any two quorums $Q_1, Q_2 subset.eq P$, inclusion--exclusion (cf. #part-ref(<dm-c-thm-pigeonhole>, [Part XII Chapter 1])) yields
  $
    |Q_1 inter Q_2| = |Q_1| + |Q_2| - |Q_1 union Q_2| >= 2(n - f) - n = n - 2 f >= f + 1.
  $
  Because at most $f$ processes are Byzantine, at least $|Q_1 inter Q_2| - f >= 1$ process in $Q_1 inter Q_2$ is honest.
] <p12-adt-proof-quorum>

Quorum intersection drives modern view-based BFT protocols such as PBFT and HotStuff. To separate safety from liveness, executions advance through numbered *views* $v = 1, 2, dots$ with rotating leaders $L_v = p_(v mod n)$. Below we formulate the clean three-phase commit-and-lock architecture of HotStuff (and note its two-phase PBFT counterpart).

#theorem("Safety and liveness invariants of view-based BFT protocols")[
  Let $n = 3 f + 1$ with unforgeable digital signatures under partial synchrony (absorbing local processing time into $Delta$), solving binary Byzantine consensus ($V = {0, 1}$). A *quorum certificate* $op("QC")_phi (v, x)$ for phase $phi in {"prep", "pre", "com"}$ is a set of $2 f + 1$ valid phase-$phi$ votes from *distinct* processes for $(v, x)$. Each honest process maintains a strictly increasing current view $v_"cur" >= 1$, a monotone highest prepare certificate $op("highQC")$ (updated only when a valid $op("QC")_"prep" (v', x')$ with $v' > op("view")(op("highQC"))$ arrives, initially $bot$ of view $0$), and a monotone lock $(v_"lock", x_"lock")$ (initially $(0, bot)$). Incoming messages tagged with future views $v' > v_"cur"$ are buffered and processed upon entering view $v'$. In view $v = v_"cur"$, each honest process signs at most one vote per `(view, phase)` pair according to:
  - *Prepare:* Upon receiving leader $L_v$'s proposal $(v, x)$, an honest process in view $v$ votes for $(v, x)$ only if it is *externally valid* (supported either by a valid $op("QC")_"prep" (v', x)$ with $1 <= v' < v$ or by $f + 1$ distinct signed initial inputs for $x$) and satisfies the *SafeNode rule*: either $v_"lock" = 0$ (unlocked), or $x = x_"lock"$, or $L_v$ attaches a valid $op("QC")_"prep" (v', x)$ with $v_"lock" <= v' < v$.
  - *Pre-Commit:* Upon receiving $op("QC")_"prep" (v, x)$ while in view $v$, an honest process updates $op("highQC")$ monotonically and signs a pre-commit vote for $(v, x)$.
  - *Commit:* Upon receiving $op("QC")_"pre" (v, x)$ while in view $v$, an honest process updates its lock $(v_"lock", x_"lock") := (v, x)$ (which strictly increases $v_"lock"$ since $v = v_"cur" > v_"lock"$ whenever no prior lock was set in view $v$) and signs a commit vote for $(v, x)$; upon receiving $op("QC")_"com" (v, x)$ (in any view), it decides $x$.
  - *View-Change:* Initially upon entering view $1$, and on timeout when advancing from $v_"cur"$ to $v_"cur" + 1$, each honest process sends its current $op("highQC")$ together with its signed initial input to $L_(v_"cur")$. Leader $L_v$ collects $2 f + 1$ view-change messages from distinct processes: if at least one carries a prepare certificate, $L_v$ proposes the value $x$ from the highest-view $op("QC")_"prep"$ received (attaching that single certificate); otherwise $L_v$ picks a binary value $x in {0, 1}$ appearing in at least $f + 1$ of the $2 f + 1$ signed inputs and attaches those $f + 1$ endorsements.
  Then:
  + *(Unconditional safety: agreement and strong validity)* Even before $op("GST")$, no two honest processes ever decide different values, and if all honest processes have the same input $w$, no honest process ever decides $1 - w$.
  + *(Post-GST liveness)* Once after $op("GST")$ all honest processes enter a view $v$ with an honest leader $L_v$ and remain in view $v$ together for at least $8 Delta$, every honest process decides in view $v$.
] <p12-adt-thm-bft-invariants>

#proof[
  *Strong validity.* Suppose all honest processes have initial input $w in {0, 1}$. Because at most $f$ processes are Byzantine and signatures are unforgeable, no set of $f + 1$ distinct signed initial inputs for $1 - w$ can ever exist. We verify by strong induction on $v >= 1$ that no $op("QC")_"prep" (v, 1 - w)$ can form: in any view $v$, an honest prepare vote for $1 - w$ requires either $f + 1$ signed inputs for $1 - w$ (impossible) or a valid $op("QC")_"prep" (v', 1 - w)$ with $1 <= v' < v$ (ruled out by the inductive hypothesis). Hence at most $f$ Byzantine votes can exist for $(v, 1 - w)$, preventing $op("QC")_"prep" (v, 1 - w)$ and thus $op("QC")_"com" (v, 1 - w)$ in every view $v >= 1$.

  *Agreement.* First, within any fixed view $v$, two prepare certificates $op("QC")_"prep" (v, x)$ and $op("QC")_"prep" (v, y)$ cannot form for $x != y$: by @p12-adt-prop-quorum, their signing quorums of size $2 f + 1$ intersect in at least $f + 1$ processes, hence at least one honest process, contradicting that an honest process signs at most one prepare vote per view.

  Now suppose some honest process decides, and let $v$ be the smallest view in which a commit certificate $op("QC")_"com" (v, x)$ forms, with signing quorum $Q_"com"$ ($|Q_"com"| = 2 f + 1$). Every honest $p in Q_"com"$ signed its commit vote while in view $v$, after receiving $op("QC")_"pre" (v, x)$ and setting $(v_"lock", x_"lock") := (v, x)$. Because $v_"cur"$ and $v_"lock"$ are strictly/monotonically nondecreasing, whenever $p$ later enters any view $v' > v$, it satisfies $v_"lock" >= v > 0$. We prove by strong induction on $v' >= v$ that no $op("QC")_"prep" (v', y)$ can form for any $y != x$. The base case $v' = v$ is single-view uniqueness. For $v' > v$, suppose for contradiction that a quorum $Q'$ forms $op("QC")_"prep" (v', y)$ with $y != x$. By @p12-adt-prop-quorum, $Q_"com" inter Q'$ contains an honest process $p$. By the inductive hypothesis, no $op("QC")_"prep" (v'', z)$ (and hence no $op("QC")_"pre" (v'', z)$, since every honest pre-commit vote requires $op("QC")_"prep"$) exists for any $v <= v'' < v'$ and $z != x$; therefore $p$'s lock when voting in view $v'$ still satisfies $v_"lock" >= v > 0$ and $x_"lock" = x$. Since $v_"lock" > 0$ and $y != x_"lock"$, the SafeNode rule permits $p$ to vote for $(v', y)$ only if $L_(v')$ supplies a valid $op("QC")_"prep" (v'', y)$ with $v <= v_"lock" <= v'' < v'$, contradicting the inductive hypothesis. Since every honest decision in view $v' >= v$ requires $op("QC")_"com" (v', y)$ and hence $op("QC")_"prep" (v', y)$, every honest decision equals $x$.

  *Post-GST liveness.* Let $t_0 >= op("GST")$ be the earliest time by which all honest processes have entered view $v$ with honest leader $L_v$, so all honest processes remain in view $v$ through at least $t_0 + 8 Delta$. Every honest process sends its view-change message upon entering view $v$, so by $t_0 + Delta$ leader $L_v$ has received $2 f + 1$ distinct view-change messages from a quorum $Q_"vc"$ (or already did so earlier, in which case its proposal is delivered to every honest process by $t_0 + Delta$ and buffered until view entry). Let $v^*_"lock"$ be the maximum lock view held by any honest process upon entering view $v$.
  - If $v^*_"lock" = 0$, every honest process is unlocked; if $L_v$ saw any prepare certificate it attaches the highest-view one, and otherwise by pigeonhole (#part-ref(<dm-c-thm-pigeonhole>, [Part XII Chapter 1])) at least one binary value $x in {0, 1}$ appears at least $f + 1$ times among the $2 f + 1$ signed inputs in $Q_"vc"$, so $L_v$'s proposal is externally valid and satisfies SafeNode at every honest process.
  - If $v^*_"lock" > 0$, some honest process received $op("QC")_"pre" (v^*_"lock", x^*)$, whose signing quorum $Q_"pre"$ of $2 f + 1$ processes all updated $op("highQC")$ to a view $>= v^*_"lock"$ (monotonically) before signing. By @p12-adt-prop-quorum, $Q_"pre" inter Q_"vc"$ contains an honest process, so the highest prepare certificate $op("QC")_"prep" (v^*, x)$ selected by $L_v$ satisfies $v^*_"lock" <= v^* < v$. Hence $L_v$'s proposal is externally valid and satisfies SafeNode at *every* honest process.
  In both cases, all honest processes process $L_v$'s proposal by $t_0 + 2 Delta$ and complete the three leader-to-all / all-to-leader rounds (Prepare, Pre-Commit, Commit) plus the final commit-QC broadcast within $6 Delta$ more, deciding $x$ by $t_0 + 8 Delta$.
] <p12-adt-proof-bft-invariants>

#remark("PBFT vs. HotStuff view-change complexity")[
  Castro--Liskov's PBFT uses only *two* voting phases (Prepare and Commit) rather than three: honest processes lock immediately on $op("QC")_"prep"$ and decide on $op("QC")_"com"$. Because a single honest process can lock without a full quorum knowing of its lock, a PBFT leader in view $v + 1$ cannot prove safety using a single $O(1)$-size certificate; instead it broadcasts all $2 f + 1$ signed view-change messages ($O(n^2)$ total authenticator work, or $O(n^3)$ in worst-case cascading view changes). HotStuff combines the extra Pre-Commit phase (which guarantees the $Q_"pre" inter Q_"vc"$ intersection used in the proof of @p12-adt-thm-bft-invariants) with *threshold signatures* compressing each $op("QC")$ to $O(1)$ size (rather than an explicit list of $2 f + 1$ individual signatures, whose broadcast to $n$ peers would still cost $Omega(n^2)$), reducing per-view authenticator complexity to $O(n)$ with optimistic responsiveness. For general state-machine replication with arbitrary command payloads, the $f + 1$ binary input witness above is replaced by an application-specific external validity predicate.
] <p12-adt-rem-pbft-hotstuff>

== Algebraic Topology of Distributed Computing <p12-adt-sec-topology>

Why does wait-free consensus fail for $2$ processes, while wait-free $k$-set agreement fails for $n + 1$ processes whenever $k <= n$? In the 1990s, Herlihy--Shavit, Borowsky--Gafni, and Saks--Zaharoglou discovered that wait-free shared-memory protocols are *simplicial subdivisions*, turning distributed computability into algebraic topology (#part-ref(<co4-u2-def-delta-complex>, [Part V Chapter 4])). Throughout this section we consider $n + 1$ processes $p_0, dots, p_n$ ($n >= 1$), so global configurations correspond to $n$-dimensional simplices.

#definition("Chromatic simplicial complexes, carrier maps, and distributed tasks")[
  + An abstract *simplicial complex* $cal(K)$ on a finite vertex set $V(cal(K))$ is a nonempty collection of nonempty subsets (simplices) closed under taking nonempty subsets; the *dimension* of a simplex $sigma$ is $dim(sigma) := |sigma| - 1$, and $cal(K)$ is *pure $n$-dimensional* if every maximal simplex has dimension $n$. Its *geometric realization* is $|cal(K)| subset.eq RR^(|V(cal(K))|)$.
  + A *chromatic complex* $(cal(K), chi)$ carries a vertex coloring $chi : V(cal(K)) -> {0, 1, dots, n}$ that is injective on every simplex $sigma in cal(K)$. A simplicial map $mu : cal(K) -> cal(L)$ is *chromatic* if $chi_cal(L) compose mu = chi_cal(K)$.
  + A *carrier map* $Phi : cal(K) -> 2^cal(L)$ assigns to each $sigma in cal(K)$ a subcomplex $Phi(sigma) subset.eq cal(L)$ such that $tau subset.eq sigma => Phi(tau) subset.eq Phi(sigma)$. A simplicial map $mu : cal(K) -> cal(L)$ is *carried by $Phi$* if $mu(sigma) in Phi(sigma)$ for all $sigma in cal(K)$.
  + A *distributed task* $T = (cal(I), cal(O), Delta)$ for $n + 1$ processes consists of a pure $n$-dimensional chromatic *input complex* $cal(I)$ (vertices $(i, v_i)$ pairing process ID with input), a pure $n$-dimensional chromatic *output complex* $cal(O)$ (vertices $(i, w_i)$), and a chromatic carrier map $Delta : cal(I) -> 2^cal(O)$ specifying the permitted output simplices $Delta(sigma)$ when only the processes in $chi(sigma)$ participate (the rest crashing initially).
  + In *$k$-set agreement* ($1 <= k <= n$), each process starts with an input from a set of size at least $n + 1$, and $Delta(sigma)$ is the subcomplex consisting of all chromatic simplices $tau$ with $chi(tau) subset.eq chi(sigma)$ such that every output value in $tau$ appears as an input in $sigma$ (*validity*) and at most $k$ distinct values appear in $tau$ (*$k$-agreement*). Since decision maps $mu$ are chromatic, full-participation executions on $sigma$ land in maximal simplices of $Delta(sigma)$ having $chi(tau) = chi(sigma)$. The case $k = 1$ is consensus.
] <p12-adt-def-complexes-tasks>

#definition("Iterated immediate snapshot (IIS) and standard chromatic subdivision")[
  + In a single *immediate snapshot* round on a participating set $S subset.eq {0, dots, n}$, the scheduler partitions $S$ into an ordered sequence of nonempty concurrency classes $(S_1, dots, S_m)$. Every process $i in S_j$ atomically writes its state and immediately receives the snapshot view $U_j := S_1 union dots.c union S_j$. In the *$R$-round Iterated Immediate Snapshot (IIS)* model, processes execute $R$ consecutive independent immediate snapshot rounds, writing their entire view from round $r - 1$ into round $r$.
  + Given a chromatic simplex $sigma$, its *standard chromatic subdivision* $op("Chi")(sigma)$ is the $1$-round IIS protocol complex on $sigma$: its vertices are pairs $(i, tau)$ where $emptyset != tau subset.eq sigma$ and $i in chi(tau)$ (meaning process $i$ observes snapshot $tau$), colored by $chi(i, tau) := i$. A set of vertices ${(i_0, tau_0), dots, (i_q, tau_q)}$ forms a simplex of $op("Chi")(sigma)$ if and only if:
    (i) the colors $i_0, dots, i_q$ are pairwise distinct;
    (ii) the faces are nested: $tau_(pi(0)) subset.eq tau_(pi(1)) subset.eq dots.c subset.eq tau_(pi(q))$ for some permutation $pi$; and
    (iii) for all $a, b$, if $i_a in chi(tau_b)$, then $tau_a subset.eq tau_b$.
  + Extending $op("Chi")$ simplexwise to a complex $cal(K)$ yields a chromatic triangulation $op("Chi")(cal(K))$ homeomorphic to $|cal(K)|$ that restricts to $op("Chi")(tau)$ on every face $tau subset.eq sigma$. Under a canonical shrinking geometric realization (placing each vertex $(i, tau)$ near the barycenter of $|tau|$ perturbed slightly toward vertex $i$), iterating $R$ rounds of IIS yields the *$R$-fold protocol complex* $cal(P)_R (cal(I)) = op("Chi")^R (cal(I))$, whose geometric mesh tends to $0$ as $R -> infinity$.
] <p12-adt-def-is-chromatic>

The IIS model is wait-free equivalent to atomic read/write shared memory for decision tasks: Borowsky--Gafni (1993) proved that each immediate snapshot object is wait-free implementable from atomic read/write registers, and conversely Borowsky--Gafni (1997) and Gafni--Rajsbaum (2010) proved that any wait-free atomic read/write protocol for a decision task can be simulated wait-free in the IIS model. The combinatorial engine behind wait-free impossibility is Sperner's lemma.

#theorem("Sperner's lemma")[
  Let $cal(T)$ be a finite triangulation (simplicial subdivision) of the standard $n$-simplex $Delta^n = op("conv")(v_0, dots, v_n)$, and let $c : V(cal(T)) -> {0, 1, dots, n}$ be a *Sperner coloring*: for every nonempty subset $I subset.eq {0, dots, n}$ and every vertex $u in V(cal(T))$ lying in the geometric face $op("conv")(v_i : i in I)$, we have $c(u) in I$. Then the number of *panchromatic* $n$-simplices in $cal(T)$---those whose $n + 1$ vertices receive all $n + 1$ distinct colors ${0, dots, n}$---is odd, and in particular at least $1$.
] <p12-adt-thm-sperner>

#proof[
  We proceed by induction on the dimension $n >= 0$. For $n = 0$, $Delta^0 = {v_0}$ has a single $0$-simplex colored $0$, so the count is $1$ (odd).

  Now let $n >= 1$ and assume the result holds in dimension $n - 1$. Call an $(n - 1)$-simplex of $cal(T)$ a *door* if its $n$ vertices carry the exact color set ${0, 1, dots, n - 1}$. Construct a finite simple graph $G = (V_G, E_G)$ whose vertex set consists of all $n$-simplices of $cal(T)$ together with one external vertex $w_"out"$. Each door in $cal(T)$ is either *not* contained in $partial Delta^n$ (so its relative interior lies in $op("int")(Delta^n)$, where it is shared by exactly two $n$-simplices of $cal(T)$, between which we place an edge of $G$) or contained in $partial Delta^n$, where it belongs to a unique $n$-simplex $sigma$, between which and $w_"out"$ we place an edge of $G$. Note that $G$ has no parallel edges: two distinct $n$-simplices share at most one $(n - 1)$-face, and (as shown below) all boundary doors lie in the single facet $partial_n Delta^n$, which contains at most one $(n - 1)$-face of any nondegenerate $n$-simplex.

  Examine the degree in $G$ of every vertex:
  + Let $sigma in cal(T)$ be an $n$-simplex and consider the multiset of $n + 1$ colors on its vertices. If $sigma$ is panchromatic (colors ${0, dots, n}$), deleting its unique vertex of color $n$ produces its unique door, so $deg_G (sigma) = 1$. If ${0, dots, n - 1} subset.eq c(sigma)$ and color $n$ does not occur, then exactly one color in ${0, dots, n - 1}$ appears twice, so deleting either copy yields a door and $deg_G (sigma) = 2$. Otherwise ${0, dots, n - 1} subset.eq.not c(sigma)$ and $deg_G (sigma) = 0$. Thus $deg_G (sigma)$ is odd if and only if $sigma$ is panchromatic.
  + For $w_"out"$, every boundary door carries all colors ${0, dots, n - 1}$. By the Sperner condition, no vertex in the facet $partial_j Delta^n$ opposite $v_j$ ($0 <= j <= n - 1$) can receive color $j$; hence no door can lie in $partial_j Delta^n$ for any $j < n$. Every boundary door therefore lies in the single facet $partial_n Delta^n = op("conv")(v_0, dots, v_(n - 1))$. On this facet, $cal(T)|_(partial_n Delta^n)$ is a triangulation of $Delta^(n - 1)$ equipped with an induced Sperner coloring into ${0, dots, n - 1}$. By the inductive hypothesis, $deg_G (w_"out")$ equals the number of panchromatic $(n - 1)$-simplices in $partial_n Delta^n$, which is odd.

  By the handshake lemma (#part-ref(<dm-g-thm-handshake>, [Part XII Chapter 2])), $sum_(u in V_G) deg_G (u) = 2 |E_G|$ is even, so $G$ has an even number of odd-degree vertices. Since $w_"out"$ has odd degree, the number of odd-degree $n$-simplices---precisely the panchromatic $n$-simplices of $cal(T)$---must be odd, hence at least $1$.
] <p12-adt-proof-sperner>

#theorem([Impossibility of wait-free $k$-set agreement])[
  For $n + 1$ processes $p_0, dots, p_n$ ($n >= 1$) and every $1 <= k <= n$:
  + No deterministic wait-free protocol in the Iterated Immediate Snapshot (IIS) model solves $k$-set agreement.
  + Consequently, no deterministic wait-free protocol solves $k$-set agreement using only atomic read/write registers.
] <p12-adt-thm-kset>

#proof[
  *Part 1 (IIS impossibility).* Since any $k$-set agreement protocol with $k <= n$ is in particular an $n$-set agreement protocol, it suffices to rule out $k = n$. Assume for contradiction that a wait-free IIS protocol $Pi$ solves $n$-set agreement for $n + 1$ processes. Restrict attention to the input simplex $Delta^n$ where process $p_i$ receives input $v_i = i$ ($0 <= i <= n$). For each nonempty face $tau subset.eq Delta^n$, consider the rooted tree of finite IIS schedules in which *all* processes in $chi(tau)$ participate in every round (crash-free on $tau$) and at least one process in $chi(tau)$ has not yet decided. At each round there are only finitely many ordered partitions of $chi(tau)$, so this tree is finitely branching; by wait-freedom, every infinite crash-free IIS execution on $tau$ reaches a decision for all processes in $chi(tau)$ in finitely many rounds, so the tree has no infinite path. By K#("\u{00F6}")nig's lemma, the tree has finite height $R_tau < infinity$. Setting $R := max_(emptyset != tau subset.eq Delta^n) R_tau >= 1$ gives a uniform round bound over all faces of $Delta^n$.

  Padding already-decided processes with dummy IIS steps through round $R$, the protocol $Pi$ defines a chromatic simplicial decision map $delta : op("Chi")^R (Delta^n) -> cal(O)$ carried by the $n$-set agreement carrier $Delta$. Define a vertex coloring $c : V(op("Chi")^R (Delta^n)) -> {0, dots, n}$ by letting $c(u)$ be the value decided at vertex $u$ (forgetting the process ID). For any nonempty face $tau subset.eq Delta^n$ with process-ID set $I = chi(tau)$, every vertex $u in V(op("Chi")^R (tau))$ arises from a valid IIS execution in which only processes in $I$ participate; by validity of $n$-set agreement, $c(u) in I$. Thus $c$ is a Sperner coloring on the finite triangulation $op("Chi")^R (Delta^n)$ of $Delta^n$.

  By @p12-adt-thm-sperner, $op("Chi")^R (Delta^n)$ contains a panchromatic $n$-simplex $sigma$ whose $n + 1$ vertices take all $n + 1$ distinct colors ${0, dots, n}$. This simplex represents a valid $R$-round IIS execution in which the $n + 1$ processes decide $n + 1$ pairwise distinct values, violating $n$-set agreement.

  *Part 2 (Atomic read/write impossibility).* Any wait-free atomic read/write protocol solving $k$-set agreement can be simulated wait-free in the IIS model (Borowsky--Gafni 1997; Gafni--Rajsbaum 2010), contradicting Part 1.
] <p12-adt-proof-kset>

The exact same simplicial framework characterizes *all* wait-free solvable tasks, turning algorithmic existence into the existence of a color-preserving simplicial map on a subdivision.

#theorem("Herlihy\u{2013}Shavit Asynchronous Computability Theorem (ACT)")[
  A distributed decision task $T = (cal(I), cal(O), Delta)$ for $n + 1$ processes admits a wait-free protocol in the atomic read/write shared-memory model if and only if there exist a finite chromatic subdivision $op("Div")(cal(I))$ of $cal(I)$ (equivalently, an integer $R >= 1$ giving the $R$-fold standard chromatic subdivision $op("Chi")^R (cal(I))$) and a chromatic simplicial map
  $
    mu : op("Div")(cal(I)) -> cal(O)
  $
  carried by $Delta$, i.e., $mu(op("Div")(sigma)) subset.eq Delta(sigma)$ for every simplex $sigma in cal(I)$.
] <p12-adt-thm-act>

#proof-sketch[
  *(Necessity)* Given a wait-free read/write protocol for $T$, apply the wait-free read/write-in-IIS simulation (Borowsky--Gafni 1997; Gafni--Rajsbaum 2010) to obtain a wait-free IIS protocol for $T$. Applying K#("\u{00F6}")nig's lemma to the crash-free IIS execution tree on each simplex $sigma in cal(I)$ and taking the maximum over the finite complex $cal(I)$ yields a uniform round bound $R >= 1$; the protocol's decision function on the $R$-round protocol complex $op("Chi")^R (cal(I))$ is then a chromatic simplicial map $mu : op("Chi")^R (cal(I)) -> cal(O)$ carried by $Delta$, exactly as in the proof of @p12-adt-thm-kset.

  *(Sufficiency)* Given an arbitrary chromatic subdivision $op("Div")(cal(I))$ and a carried chromatic map $mu : op("Div")(cal(I)) -> cal(O)$, we invoke two landmark ingredients from Herlihy--Shavit (1999):
  + *Chromatic simplicial approximation:* Ordinary Lebesgue-number simplicial approximation produces a simplicial map $psi : op("Chi")^R (cal(I)) -> op("Div")(cal(I))$ that need not preserve vertex colors (for instance, in dimension $1$, an interior vertex of $op("Chi")^R$ of color $1$ may coincide geometrically with a vertex of $op("Div")$ of color $0$). Herlihy--Shavit prove a dedicated *chromatic simplicial approximation theorem* (perturbing a fine simplicial approximation into a color-preserving one) yielding an integer $R >= 1$ and a chromatic simplicial map $phi : op("Chi")^R (cal(I)) -> op("Div")(cal(I))$ carried by the identity carrier $sigma |-> op("Div")(sigma)$.
  + *Wait-free IIS simulation:* Processes run $R$ rounds of Borowsky--Gafni's (1993) wait-free read/write immediate-snapshot simulation starting from their inputs to compute a vertex $v in op("Chi")^R (cal(I))$, and output $(mu compose phi)(v)$. Because $phi$ is carried by $sigma |-> op("Div")(sigma)$ and $mu$ is carried by $Delta$, the composite $mu compose phi$ is chromatic and carried by $Delta$, so the resulting simplex lies in $Delta(sigma)$ whenever processes in $chi(sigma)$ participate.
] <p12-adt-proof-act>

#remark([Homological obstructions, connectivity, and $t$-resilience])[
  The Asynchronous Computability Theorem translates distributed impossibility into topological invariants (#part-ref(<co3-sec-connected>, [Part V Chapter 1]), #part-ref(<co4-unit-homology>, [Part V Chapter 4]), #part-ref(<p5-note-higher-homotopy>, [Part V Extended Note 1])). For binary consensus, the input complex $cal(I)$ is path-connected ($H_0(|cal(I)|) tilde.equiv ZZ$, #part-ref(<co4-u2-thm-h0>, [Part V Chapter 4])), so $|op("Chi")^R (cal(I))|$ stays connected, whereas the subcomplex of legal consensus outputs $union_(sigma in cal(I)) Delta(sigma) subset.eq cal(O)$ splits into two disjoint components ($0$-decided and $1$-decided, $H_0 tilde.equiv ZZ^2$); no continuous map can map a connected space into this union while meeting both components as required by boundary validity. For $k$-set agreement, the obstruction shifts to higher dimension: no continuous map retracts the $n$-disk $|Delta^n|$ onto its boundary sphere $S^(n - 1)$ (#part-ref(<co4-u2-exer-retract>, [Part V Chapter 4])), the continuous avatar of @p12-adt-thm-sperner. More generally, the *BG-simulation* reduces $t$-resilient $(n + 1)$-process $k$-set agreement to wait-free $(t + 1)$-process $k$-set agreement, proving that $t$-resilient $k$-set agreement is impossible whenever $k <= t$.
] <p12-adt-rem-homology-obstruction>

#reference-note[
  For linearizability and the consensus hierarchy, see M. P. Herlihy and J. M. Wing, "Linearizability: A Correctness Condition for Concurrent Objects" (1990), and M. Herlihy, "Wait-Free Synchronization" (1991). The FLP theorem is proved in M. J. Fischer, N. A. Lynch, and M. S. Paterson, "Impossibility of Distributed Consensus with One Faulty Process" (1985). For Byzantine consensus and partial synchrony, see M. Pease, R. Shostak, and L. Lamport (1980), C. Dwork, N. Lynch, and L. Stockmeyer (1988), M. Castro and B. Liskov (PBFT, 1999), and M. Yin, D. Malkhi, M. K. Reiter, G. G. Gueta, and I. Abraham (HotStuff, 2019). For distributed algebraic topology and IIS simulations, see E. Borowsky and E. Gafni (1993, 1997), M. Herlihy and N. Shavit, "The Topological Structure of Asynchronous Computability" (1999), E. Gafni and S. Rajsbaum (2010), and the monograph M. Herlihy, D. Kozlov, and S. Rajsbaum, *Distributed Computing Through Combinatorial Topology* (2014).
] <p12-adt-ref-note>

== Exercises <p12-adt-sec-exercises>

#exercise("Consensus number of test-and-set and fetch-and-add")[
  A `test-and-set` register holds a bit initialized to $0$ and atomically sets it to $1$ while returning its prior value; a `fetch-and-add(k)` register atomically adds $k in ZZ$ to an integer and returns the prior value.
  + Give explicit $2$-process wait-free binary consensus protocols using (i) one `test-and-set` register and SWMR registers, and (ii) one `fetch-and-add` register and SWMR registers.
  + Using a critical-configuration indistinguishability argument as in @p12-adt-prop-herlihy-hierarchy, prove that neither `test-and-set` nor `fetch-and-add` solves $3$-process wait-free consensus, establishing $op("cn")("test-and-set") = op("cn")("fetch-and-add") = 2$.
] <p12-adt-ex-tas-faa>

#exercise("FLP under nontriviality and breaking FLP with failure detectors")[
  + Verify that the proof of @p12-adt-thm-flp requires only *nontriviality* (there exist initial configurations reaching $0$ and $1$, respectively) rather than full validity.
  + Recall that an eventually strong failure detector $diamond.stroked cal(S)$ satisfies *strong completeness* (every crashed process is eventually permanently suspected by every correct process) and *eventual weak accuracy* (there is a time after which some correct process is never suspected by any correct process). Sketch the Chandra--Toueg rotating-coordinator protocol solving consensus for $f < n slash 2$ using $diamond.stroked cal(S)$, and explain why the infinite round-robin construction in the proof of @p12-adt-thm-flp fails to produce a $diamond.stroked cal(S)$-admissible execution (even though any finite prefix of failure-detector histories can be extended arbitrarily).
] <p12-adt-ex-flp-fd>

#exercise("Signed synchronous Byzantine broadcast vs. partial synchrony")[
  In a synchronous network with unforgeable digital signatures, the Dolev--Strong protocol solves Byzantine broadcast (a designated sender broadcasts $v$, all honest peers agree on $v$ and output $v$ if the sender is honest) for *any* $f < n$ in $f + 1$ rounds: in round $r$ ($1 <= r <= f + 1$), an honest process accepts a value $w$ only if accompanied by a valid signature chain of $r$ *distinct process identities* starting with the designated sender's signature, and forwards the chain after appending its own signature.
  + Pinpoint the exact step in Scenario 3 of the proof of @p12-adt-thm-psl that fails when processes attach unforgeable end-to-end origin signatures to initial inputs and forwarded payloads (and explain why merely signing link messages with the direct sender's key does not break the proof).
  + Explain why unforgeable signatures do *not* break the split-brain argument of @p12-adt-prop-quorum (Part 1) under partial synchrony.
] <p12-adt-ex-bft-signed>

#exercise("Sperner's lemma, Brouwer's fixed-point theorem, and approximate agreement")[
  + Let $f : Delta^n -> Delta^n$ be continuous in barycentric coordinates $x = (x_0, dots, x_n)$ ($x_i >= 0$, $sum_i x_i = 1$). On a sequence of triangulations $cal(T)_m$ of $Delta^n$ with mesh $-> 0$, color each vertex $x in V(cal(T)_m)$ by an index $c(x) in {0, dots, n}$ satisfying $x_(c(x)) > 0$ and $f(x)_(c(x)) <= x_(c(x))$. Verify that $c$ is a Sperner coloring, apply @p12-adt-thm-sperner, and pass to a convergent subsequence by compactness to prove Brouwer's fixed-point theorem.
  + In *$epsilon$-approximate agreement* ($epsilon > 0$), $n + 1$ processes with real inputs $v_i in [0, 1]$ must output values $w_i$ lying in $[min_j v_j, max_j v_j]$ (over participating inputs) with $|w_i - w_j| <= epsilon$ for all $i, j$. Show directly that $R$-round IIS with the *nested-snapshot averaging update* (each process replaces its estimate by the arithmetic mean of the estimates in its immediate snapshot view $U_j$) shrinks the estimate diameter by a factor of at most $n slash (n + 1)$ per round (using $|bar(v) - bar(u)| <= (1 - |U| slash |V|) D$ for nested views $U subset.eq V$), solving $epsilon$-approximate agreement wait-free in $R = ceil(log_((n + 1) slash n)(1 slash epsilon))$ rounds. Explain both how restricting inputs to a finite grid yields a carried simplicial map on $op("Chi")^R (cal(I))$ illustrating @p12-adt-thm-act, and why the $epsilon = 0$ limit is impossible (restricting inputs to ${0, 1}$ and thresholding the common real output at $1 slash 2$ would solve binary consensus, contradicting @p12-adt-thm-rw-cn1).
] <p12-adt-ex-sperner-approx>
