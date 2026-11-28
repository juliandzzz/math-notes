#import "/notes/common/template.typ": appendix-section, solution

#appendix-section([Chapter 10 --- Models and Fundamental Algorithms])

#solution(<dm-da-exer-flood-path>)[
  Let $P_n$ have vertices $v_1-v_2-dots-v_n$. If the root is $v_1$, then $v_i$ is first informed at the end of round $i-1$ (with $v_1$ informed at time zero), and its parent is $v_(i-1)$ for $i>1$. Each vertex sends once along each incident channel, so each of the $n-1$ edges carries one message in each direction: exactly $2(n-1)$ directed messages. For $n=1$, this is zero.

  If the root is $v_j$, then $v_i$ is first informed at the end of round $|i-j|$. Its parent is the neighbor one step closer to $v_j$: $v_(i+1)$ when $i<j$ and $v_(i-1)$ when $i>j$. The last vertex is reached after $max(j-1,n-j)$ rounds, the root's eccentricity in the path. The number of directed messages remains $2(n-1)$ because each vertex still forwards once on each incident channel.
]