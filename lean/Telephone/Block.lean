import Telephone.Lists
/-!
A local broadcast: from a root, `m` vertices are informed in `L` rounds by doubling, provided every
vertex of the live set has at least `m - 1` live neighbours and `m ≤ 2 ^ L`.
-/
namespace Telephone
variable {n : Nat} {g : Graph n}

/-- `B` is informed from `r` within `t` rounds inside `U`; `σ` is the round and `π` the caller. -/
structure Grown (g : Graph n) (U : List (Fin n)) (r : Fin n) (t : Nat) (B : List (Fin n))
    (σ : Fin n → Nat) (π : Fin n → Fin n) : Prop where
  nodup : B.Nodup
  sub : ∀ x ∈ B, x ∈ U
  root : r ∈ B
  zero : σ r = 0
  time : ∀ x ∈ B, σ x ≤ t
  call : ∀ x ∈ B, x ≠ r → π x ∈ B ∧ g.adj (π x) x = true ∧ σ (π x) < σ x
  inj : ∀ x ∈ B, ∀ y ∈ B, x ≠ r → y ≠ r → π x = π y → σ x = σ y → x = y

theorem grow_round {U : List (Fin n)} (hU : U.Nodup) {r : Fin n} {t m : Nat}
    (hdeg : ∀ x ∈ U, m ≤ (U.filter (g.adj x)).length + 1)
    {S : List (Fin n)} {σ : Fin n → Nat} {π : Fin n → Fin n} (G : Grown g U r t S σ π)
    (hS : S.length ≤ m) (Q : List (Fin n)) (hQ : Q.Nodup) (hQS : ∀ q ∈ Q, q ∈ S) :
    ∃ B σ' π', Grown g U r (t + 1) B σ' π' ∧ (∀ x ∈ S, x ∈ B ∧ σ' x ≤ t) ∧
      B.length = min m (S.length + Q.length) ∧ (∀ x ∈ B, x ∈ S ∨ π' x ∈ Q) := by
  induction Q with
  | nil =>
    refine ⟨S, σ, π, { G with time := fun x hx => Nat.le_succ_of_le (G.time x hx) },
      fun x hx => ⟨hx, G.time x hx⟩, by simp only [List.length_nil]; omega, fun x hx => Or.inl hx⟩
  | cons q Q ih =>
    rw [List.nodup_cons] at hQ
    obtain ⟨B, σ', π', G', h1, h2, h3⟩ := ih hQ.2 fun x hx => hQS x (List.mem_cons_of_mem _ hx)
    by_cases hB : B.length = m
    · refine ⟨B, σ', π', G', h1, by simp only [List.length_cons]; omega, fun x hx => ?_⟩
      rcases h3 x hx with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
    · have hqS := hQS q (List.mem_cons_self ..)
      have hqB := (h1 q hqS).1
      have hlen : (B.erase q).length < (U.filter (g.adj q)).length := by
        have a := hdeg q (G'.sub q hqB)
        have b := List.length_erase_of_mem hqB
        have c := List.length_pos_of_mem hqB
        omega
      obtain ⟨x, hxf, hxe⟩ := exists_fresh (Nodup.filter (g.adj q) hU) hlen
      obtain ⟨hxU, hqx⟩ := List.mem_filter.1 hxf
      have hxq : x ≠ q := fun e => by
        rw [e, g.loopless q] at hqx; exact absurd hqx (by simp)
      have hxB : x ∉ B := fun h => hxe ((List.mem_erase_of_ne hxq).2 h)
      have hxr : x ≠ r := fun e => hxB (e ▸ G'.root)
      have hne : ∀ y ∈ B, y ≠ x := fun y hy e => hxB (e ▸ hy)
      have hB2 : B.length < m := by omega
      refine ⟨B ++ [x], fun y => if y = x then t + 1 else σ' y,
        fun y => if y = x then q else π' y, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
      · exact nodup_append G'.nodup (by simp) fun y hy h => hne y hy (List.mem_singleton.1 h)
      · intro y hy
        rcases List.mem_append.1 hy with hy | hy
        · exact G'.sub y hy
        · exact List.mem_singleton.1 hy ▸ hxU
      · exact List.mem_append_left _ G'.root
      · simp only [if_neg hxr.symm]; exact G'.zero
      · intro y hy
        rcases List.mem_append.1 hy with hy | hy
        · simp only [if_neg (hne y hy)]; exact G'.time y hy
        · simp [List.mem_singleton.1 hy]
      · intro y hy hyr
        rcases List.mem_append.1 hy with hy | hy
        · obtain ⟨a1, a2, a3⟩ := G'.call y hy hyr
          simp only [if_neg (hne y hy), if_neg (hne _ a1)]
          exact ⟨List.mem_append_left _ a1, a2, a3⟩
        · have e := List.mem_singleton.1 hy
          subst e
          simp only [if_true, if_neg hxq.symm]
          exact ⟨List.mem_append_left _ hqB, hqx, Nat.lt_succ_of_le (h1 q hqS).2⟩
      · -- a new call of `q` in round `t + 1` differs from all calls made so far
        have key : ∀ y ∈ B, y ≠ r → q = π' y → t + 1 = σ' y → False := by
          intro y hy hyr e1 e2
          rcases h3 y hy with h | h
          · have := (h1 y h).2; omega
          · exact hQ.1 (e1 ▸ h)
        intro y hy z hz hyr hzr e1 e2
        rcases List.mem_append.1 hy with hy' | hy' <;> rcases List.mem_append.1 hz with hz' | hz'
        · simp only [if_neg (hne y hy'), if_neg (hne z hz')] at e1 e2
          exact G'.inj y hy' z hz' hyr hzr e1 e2
        · have e := List.mem_singleton.1 hz'
          subst e
          simp only [if_true, if_neg (hne y hy')] at e1 e2
          exact (key y hy' hyr e1.symm e2.symm).elim
        · have e := List.mem_singleton.1 hy'
          subst e
          simp only [if_true, if_neg (hne z hz')] at e1 e2
          exact (key z hz' hzr e1 e2).elim
        · rw [List.mem_singleton.1 hy', List.mem_singleton.1 hz']
      · intro y hy
        have := h1 y hy
        simp only [if_neg (hne y this.1)]
        exact ⟨List.mem_append_left _ this.1, this.2⟩
      · simp only [List.length_append, List.length_cons, List.length_nil]; omega
      · intro y hy
        rcases List.mem_append.1 hy with hy | hy
        · simp only [if_neg (hne y hy)]
          rcases h3 y hy with h | h
          · exact Or.inl h
          · exact Or.inr (List.mem_cons_of_mem _ h)
        · simp [List.mem_singleton.1 hy]

theorem grow_block {U : List (Fin n)} (hU : U.Nodup) {r : Fin n} (hr : r ∈ U) {m L : Nat}
    (hm : 1 ≤ m) (hL : m ≤ 2 ^ L) (hdeg : ∀ x ∈ U, m ≤ (U.filter (g.adj x)).length + 1) :
    ∃ B σ π, Grown g U r L B σ π ∧ B.length = m := by
  have : ∀ t, ∃ B σ π, Grown g U r t B σ π ∧ B.length = min m (2 ^ t) := by
    intro t
    induction t with
    | zero =>
      refine ⟨[r], fun _ => 0, fun x => x, ⟨by simp, ?_, by simp, rfl, by simp, ?_, ?_⟩, ?_⟩
      · intro x hx; rw [List.mem_singleton.1 hx]; exact hr
      · intro x hx h; exact absurd (List.mem_singleton.1 hx) h
      · intro x hx y _ h; exact absurd (List.mem_singleton.1 hx) h
      · simp only [List.length_singleton, Nat.pow_zero]; omega
    | succ t ih =>
      obtain ⟨S, σ, π, G, hl⟩ := ih
      obtain ⟨B, σ', π', G', _, hl', _⟩ :=
        grow_round hU hdeg G (by omega) S G.nodup fun _ h => h
      refine ⟨B, σ', π', G', ?_⟩
      rw [Nat.pow_succ]
      omega
  obtain ⟨B, σ, π, G, hl⟩ := this L
  exact ⟨B, σ, π, G, by omega⟩

end Telephone
