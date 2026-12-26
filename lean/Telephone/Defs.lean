/-!
# Telephone broadcasting: the definitions

Everything a reader needs in order to understand the final statements in `Main.lean`.
Vertices are `0, …, n-1`, that is, elements of `Fin n`.
-/
namespace Telephone

/-- A finite simple undirected graph on `n` vertices: no loops, no parallel edges. -/
structure Graph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ v, adj v v = false

/-- `Walk g u k v`: there is a walk with `k` edges from `u` to `v`. -/
inductive Walk {n : Nat} (g : Graph n) (u : Fin n) : Nat → Fin n → Prop
  | nil : Walk g u 0 u
  | step {k : Nat} {v w : Fin n} : Walk g u k v → g.adj v w = true → Walk g u (k + 1) w

/-- Any two vertices are joined by a walk. -/
def Connected {n : Nat} (g : Graph n) : Prop := ∀ u v, ∃ k, Walk g u k v

/-- All vertices, each listed once. -/
def vertices (n : Nat) : List (Fin n) := List.ofFn (fun i : Fin n => i)

/-- The number of neighbours of `v`. -/
def degree {n : Nat} (g : Graph n) (v : Fin n) : Nat := ((vertices n).filter (g.adj v)).length

/-- `d` is the minimum degree: a lower bound for all degrees that is attained. -/
def MinDegree {n : Nat} (g : Graph n) (d : Nat) : Prop :=
  (∀ v, d ≤ degree g v) ∧ ∃ v, degree g v = d

/-- A round is a list of calls `(caller, receiver)`. -/
abbrev Round (n : Nat) := List (Fin n × Fin n)

/-- The round `r` is legal when exactly the members of `known` have the message: at least one
call is made, no vertex takes part in two calls (the calls form a matching), and every call goes
along an edge from a vertex that has the message to one that does not. -/
def Legal {n : Nat} (g : Graph n) (known : List (Fin n)) (r : Round n) : Prop :=
  r ≠ [] ∧ (r.flatMap (fun e => [e.1, e.2])).Nodup ∧
    ∀ e ∈ r, e.1 ∈ known ∧ e.2 ∉ known ∧ g.adj e.1 e.2 = true

/-- `Run g known rs`: starting when exactly `known` is informed, the rounds `rs` are legal one after
the other, receivers are informed from the next round on, and at the end everyone is informed. -/
def Run {n : Nat} (g : Graph n) : List (Fin n) → List (Round n) → Prop
  | known, [] => ∀ v, v ∈ known
  | known, r :: rs => Legal g known r ∧ Run g (known ++ r.map Prod.snd) rs

/-- A schedule that broadcasts from `s`: at time zero only `s` has the message. Its number of
rounds is the length of the list. -/
def Broadcast {n : Nat} (g : Graph n) (s : Fin n) (rs : List (Round n)) : Prop := Run g [s] rs

/-- `b` is the broadcast time `b(s, G)`: the least number of rounds of a broadcast from `s`. -/
def IsTimeFrom {n : Nat} (g : Graph n) (s : Fin n) (b : Nat) : Prop :=
  (∃ rs, Broadcast g s rs ∧ rs.length = b) ∧ ∀ rs, Broadcast g s rs → b ≤ rs.length

/-- `b` is the broadcast time `b(G)`: the largest `b(s, G)` over all originators `s`. -/
def IsBroadcastTime {n : Nat} (g : Graph n) (b : Nat) : Prop :=
  (∃ s, IsTimeFrom g s b) ∧ ∀ s b', IsTimeFrom g s b' → b' ≤ b

/-- The binary logarithm rounded up, for arguments at least 1 (see `ceilLog2_spec`). -/
def ceilLog2 (d : Nat) : Nat := if d ≤ 1 then 0 else Nat.log2 (d - 1) + 1

/-- `ceilLog2 d` is the least `l` with `d ≤ 2 ^ l`. -/
theorem ceilLog2_spec (d : Nat) : d ≤ 2 ^ ceilLog2 d ∧ ∀ l, d ≤ 2 ^ l → ceilLog2 d ≤ l := by
  unfold ceilLog2
  split
  · next h => exact ⟨by simpa using h, fun l _ => Nat.zero_le l⟩
  · next h =>
    have h1 : d - 1 ≠ 0 := by omega
    refine ⟨?_, fun l hl => ?_⟩
    · have := (Nat.log2_lt h1).1 (Nat.lt_succ_self (Nat.log2 (d - 1)))
      have e : (Nat.log2 (d - 1)).succ = Nat.log2 (d - 1) + 1 := rfl
      rw [e] at this
      omega
    · have : Nat.log2 (d - 1) < l := (Nat.log2_lt h1).2 (by omega)
      omega

end Telephone
