import Telephone.Pack
/-!
Removing a block, and the plan for all of `H`.
-/
namespace Telephone
variable {n : Nat} {g : Graph n}

/-- The live set after the removal of `B`. -/
def without (U B : List (Fin n)) : List (Fin n) := U.filter (fun x => decide (x ∉ B))

theorem mem_without {U B : List (Fin n)} {x : Fin n} : x ∈ without U B ↔ x ∈ U ∧ x ∉ B := by
  simp [without, List.mem_filter]

theorem length_without {U B : List (Fin n)} (hU : U.Nodup) (hB : B.Nodup) (h : ∀ x ∈ B, x ∈ U) :
    (without U B).length + B.length = U.length := by
  have hd : ((without U B) ++ B).Nodup :=
    nodup_append (Nodup.filter _ hU) hB fun x hx => (mem_without.1 hx).2
  have h1 := length_le_of_subset hd (b := U) fun x hx => by
    rcases List.mem_append.1 hx with hx | hx
    · exact (mem_without.1 hx).1
    · exact h x hx
  have h2 := length_le_of_subset hU (b := (without U B) ++ B) fun x hx => by
    by_cases hxB : x ∈ B
    · exact List.mem_append_right _ hxB
    · exact List.mem_append_left _ (mem_without.2 ⟨hx, hxB⟩)
  rw [List.length_append] at h1 h2
  omega

/-- Removing a block next to the centre `i`. No external block was removed before. -/
theorem good_local {H : Fin n → Prop} {ctr : Nat → Fin n} {c m p L N h : Nat}
    (S : Setup g H ctr c m p L N h) {U : List (Fin n)} (hU : U.Nodup) (hUH : ∀ x ∈ U, H x)
    {τ₀ : Fin n → Nat} {Y : List (Fin n)} (hB : Before H m L N U 0 τ₀ Y)
    {r : Fin n} {B : List (Fin n)} {σ : Fin n → Nat} {ρ : Fin n → Fin n}
    (G₀ : Grown g U r L B σ ρ) (hBl : B.length = m) {i : Nat} (hi : i < c)
    (hir : g.adj (ctr i) r = true) (hN : 3 * i + 1 + (U.length - 1) / m ≤ N)
    (ih : ∀ τ₁ Y₁, Before H m L N (without U B) 0 τ₁ Y₁ →
      ∃ τ π W, Good g H ctr c m L N h (without U B) 0 τ₁ τ π W) :
    ∃ τ π W, Good g H ctr c m L N h U 0 τ₀ τ π W := by
  have hm := S.hm
  have hlen := length_without hU G₀.nodup G₀.sub
  rw [hBl] at hlen
  have hne : U ≠ [] := List.ne_nil_of_mem (G₀.sub r G₀.root)
  obtain ⟨b1, _, _⟩ := hB hne
  simp only [Nat.mul_zero, Nat.add_zero] at b1
  have hdiv : without U B ≠ [] →
      ((without U B).length - 1) / m + 1 = (U.length - 1) / m := fun h0 => by
    have := List.length_pos_iff.2 h0
    have e : (without U B).length = U.length - m := by omega
    rw [e]
    exact block_div (by omega) (by omega)
  let a := N + 1 - (U.length - 1) / m
  have ha : a + (U.length - 1) / m = N + 1 := by simp only [a]; omega
  obtain ⟨τ, π, W, G⟩ := ih (fun x => if x ∈ B then a + σ x else τ₀ x) [] (fun h0 => by
    simp only [Nat.mul_zero, Nat.add_zero]
    have hd := hdiv h0
    have key : ∀ x, H x → x ∉ without U B →
        (if x ∈ B then a + σ x else τ₀ x) + ((without U B).length - 1) / m < N + L + 1 := by
      intro x hx hxU
      by_cases hxB : x ∈ B
      · have := G₀.time x hxB
        simp only [if_pos hxB]; omega
      · simp only [if_neg hxB]
        have := b1 x hx fun h => hxU (mem_without.2 ⟨h, hxB⟩)
        omega
    have := Nat.mod_lt ((without U B).length - 1) (by omega : 0 < m)
    exact ⟨fun x hx hxU => Nat.le_of_lt (key x hx hxU), fun x hx hxU _ => key x hx hxU,
      by simp only [List.length_nil]; omega⟩)
  have hBn : ∀ x ∈ B, x ∉ without U B := fun x hx h => (mem_without.1 h).2 hx
  have hBH : ∀ x ∈ B, H x := fun x hx => hUH x (G₀.sub x hx)
  have hτB : ∀ x ∈ B, τ x = a + σ x := fun x hx => by
    rw [G.old x (hBH x hx) (hBn x hx)]; simp [hx]
  have hBW : ∀ x ∈ B, x ∉ W := fun x hx h => hBn x hx (G.wmem x h).1
  have hsplit : ∀ x ∈ U, x ∈ B ∨ (x ∉ B ∧ x ∈ without U B) := fun x hx => by
    by_cases h : x ∈ B
    · exact Or.inl h
    · exact Or.inr ⟨h, mem_without.2 ⟨hx, h⟩⟩
  have hsub : ∀ x, x ∉ U → x ∉ without U B := fun x h h' => h (mem_without.1 h').1
  have hdiv' : ∀ x ∈ without U B, ((without U B).length - 1) / m + 1 = (U.length - 1) / m :=
    fun x hx => hdiv (List.ne_nil_of_mem hx)
  -- later calls come too late to collide with calls in the block or its root
  have hlate : ∀ x ∈ B, ∀ w ∈ without U B, w ∉ W →
      (if x = r then ctr i else ρ x) = π w → τ x = τ w → False := by
    intro x hx w hw hwW h1 h2
    have hd := hdiv' w hw
    by_cases hxr : x = r
    · simp only [if_pos hxr] at h1
      have h3 := G.roots w hw hwW (h1 ▸ S.ctrH i hi)
      simp only [Nat.mul_zero, Nat.add_zero] at h3
      rw [hτB x hx, hxr, G₀.zero] at h2
      omega
    · simp only [if_neg hxr] at h1
      have h4 := (G₀.call x hx hxr).1
      have h3 := G.after w hw hwW (h1 ▸ hBH _ h4) (h1 ▸ hBn _ h4)
      simp only [Nat.mul_zero, Nat.add_zero] at h3
      have := G₀.time x hx
      rw [hτB x hx] at h2
      omega
  have hGe := G.ext
  simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add] at hGe
  refine ⟨τ, fun x => if x ∈ B then (if x = r then ctr i else ρ x) else π x, W,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x hx hxU
    rw [G.old x hx (hsub x hxU)]
    exact if_neg fun h => hxU (G₀.sub x h)
  · exact fun w hw => ⟨(mem_without.1 (G.wmem w hw).1).1, (G.wmem w hw).2⟩
  · intro x hx hxW
    rcases hsplit x hx with hxB | ⟨hxB, hx'⟩
    · simp only [if_pos hxB]
      by_cases hxr : x = r
      · simp only [if_pos hxr]
        rw [hτB x hxB]
        exact ⟨hxr ▸ hir, Or.inr ⟨i, hi, rfl, by omega⟩⟩
      · simp only [if_neg hxr]
        obtain ⟨c1, c2, c3⟩ := G₀.call x hxB hxr
        rw [hτB x hxB, hτB _ c1]
        exact ⟨c2, Or.inl ⟨hBH _ c1, by omega⟩⟩
    · simp only [if_neg hxB]
      exact G.call x hx' hxW
  · intro x hx y hy hxW hyW h1 h2
    rcases hsplit x hx with hxB | ⟨hxB, hx'⟩ <;> rcases hsplit y hy with hyB | ⟨hyB, hy'⟩
    · simp only [if_pos hxB, if_pos hyB] at h1
      by_cases hxr : x = r <;> by_cases hyr : y = r
      · rw [hxr, hyr]
      · simp only [if_pos hxr, if_neg hyr] at h1
        exact absurd (h1 ▸ hBH _ (G₀.call y hyB hyr).1) (S.ctrH i hi)
      · simp only [if_neg hxr, if_pos hyr] at h1
        exact absurd (h1 ▸ hBH _ (G₀.call x hxB hxr).1) (S.ctrH i hi)
      · simp only [if_neg hxr, if_neg hyr] at h1
        rw [hτB x hxB, hτB y hyB] at h2
        exact G₀.inj x hxB y hyB hxr hyr h1 (by omega)
    · simp only [if_pos hxB, if_neg hyB] at h1
      exact (hlate x hxB y hy' hyW h1 h2).elim
    · simp only [if_neg hxB, if_pos hyB] at h1
      exact (hlate y hyB x hx' hxW h1.symm h2.symm).elim
    · simp only [if_neg hxB, if_neg hyB] at h1
      exact G.inj x hx' y hy' hxW hyW h1 h2
  · simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add]; omega
  · intro x hx
    rcases hsplit x hx with hxB | ⟨hxB, hx'⟩
    · rw [hτB x hxB]
      have h1 := G₀.time x hxB
      have h2 := count_le (by omega : 1 ≤ m) (by omega : m * W.length ≤ U.length - 1)
      omega
    · exact G.due x hx'
  · intro b
    obtain ⟨Z, hZ1, hZ2⟩ := G.late b
    refine ⟨Z, by omega, ?_⟩
    intro w hw hwW h1 h2 h3
    rcases hsplit w hw with hxB | ⟨hxB, hx'⟩
    · simp only [if_pos hxB] at h2 h3
      by_cases hwr : w = r
      · simp only [if_pos hwr] at h2; exact absurd h2 (S.ctrH i hi)
      · simp only [if_neg hwr] at h3
        exact absurd (G₀.sub _ (G₀.call w hxB hwr).1) h3
    · simp only [if_neg hxB] at h2 h3 ⊢
      exact hZ2 w hx' hwW h1 h2 (hsub _ h3)
  · intro w hw hwW h2 h3
    simp only [Nat.mul_zero, Nat.add_zero]
    rcases hsplit w hw with hxB | ⟨hxB, hx'⟩
    · simp only [if_pos hxB] at h2 h3
      by_cases hwr : w = r
      · simp only [if_pos hwr] at h2; exact absurd h2 (S.ctrH i hi)
      · simp only [if_neg hwr] at h3
        exact absurd (G₀.sub _ (G₀.call w hxB hwr).1) h3
    · simp only [if_neg hxB] at h2 h3
      have := G.after w hx' hwW h2 (hsub _ h3)
      have hd := hdiv' w hx'
      simp only [Nat.mul_zero, Nat.add_zero] at this
      omega
  · intro w hw hwW h2
    simp only [Nat.mul_zero, Nat.add_zero]
    rcases hsplit w hw with hxB | ⟨hxB, hx'⟩
    · rw [hτB w hxB]; omega
    · simp only [if_neg hxB] at h2
      have := G.roots w hx' hwW h2
      have hd := hdiv' w hx'
      simp only [Nat.mul_zero, Nat.add_zero] at this
      omega

/-- Removing an external block. -/
theorem good_external {H : Fin n → Prop} {ctr : Nat → Fin n} {c m p L N h : Nat}
    (S : Setup g H ctr c m p L N h) {U : List (Fin n)} (hU : U.Nodup) (hUH : ∀ x ∈ U, H x)
    {e : Nat} {τ₀ : Fin n → Nat} {Y : List (Fin n)} (hB : Before H m L N U e τ₀ Y)
    {r : Fin n} {B : List (Fin n)} {σ : Fin n → Nat} {ρ : Fin n → Fin n}
    (G₀ : Grown g U r L B σ ρ) (hBl : B.length = m)
    (hN : h + 1 + (U.length + m * e - 1) / m ≤ N)
    (ih : ∀ τ₁ Y₁, Before H m L N (without U B) (e + 1) τ₁ Y₁ →
      ∃ τ π W, Good g H ctr c m L N h (without U B) (e + 1) τ₁ τ π W) :
    ∃ τ π W, Good g H ctr c m L N h U e τ₀ τ π W := by
  have hm := S.hm
  have hlen := length_without hU G₀.nodup G₀.sub
  rw [hBl] at hlen
  have hne : U ≠ [] := List.ne_nil_of_mem (G₀.sub r G₀.root)
  obtain ⟨b1, b2, b3⟩ := hB hne
  have hF : (without U B).length + m * (e + 1) = U.length + m * e := by
    rw [Nat.mul_succ]; omega
  have hBn : ∀ x ∈ B, x ∉ without U B := fun x hx h => (mem_without.1 h).2 hx
  have hBH : ∀ x ∈ B, H x := fun x hx => hUH x (G₀.sub x hx)
  obtain ⟨τ, π, W, G⟩ := ih (fun x => if x ∈ B then h + 1 + σ x else τ₀ x) Y (fun h0 => by
    rw [hF]
    refine ⟨fun x hx hxU => ?_, fun x hx hxU hxY => ?_, b3⟩
    · by_cases hxB : x ∈ B
      · have := G₀.time x hxB
        simp only [if_pos hxB]; omega
      · simp only [if_neg hxB]
        exact b1 x hx fun h => hxU (mem_without.2 ⟨h, hxB⟩)
    · by_cases hxB : x ∈ B
      · have := G₀.time x hxB
        simp only [if_pos hxB]; omega
      · simp only [if_neg hxB]
        exact b2 x hx (fun h => hxU (mem_without.2 ⟨h, hxB⟩)) hxY)
  have hτB : ∀ x ∈ B, τ x = h + 1 + σ x := fun x hx => by
    rw [G.old x (hBH x hx) (hBn x hx)]; simp [hx]
  have hsplit : ∀ x ∈ U, x ∈ B ∨ (x ∉ B ∧ x ∈ without U B) := fun x hx => by
    by_cases h : x ∈ B
    · exact Or.inl h
    · exact Or.inr ⟨h, mem_without.2 ⟨hx, h⟩⟩
  have hsub : ∀ x, x ∉ U → x ∉ without U B := fun x h h' => h (mem_without.1 h').1
  have hlate : ∀ x ∈ B, x ≠ r → ∀ w ∈ without U B, w ∉ W → ρ x = π w → τ x = τ w → False := by
    intro x hx hxr w hw hwW h1 h2
    have h4 := (G₀.call x hx hxr).1
    have h3 := G.after w hw hwW (h1 ▸ hBH _ h4) (h1 ▸ hBn _ h4)
    rw [hF] at h3
    have := G₀.time x hx
    rw [hτB x hx] at h2
    omega
  have hGe := G.ext
  rw [hF] at hGe
  have hrW : ∀ x, x ∉ r :: W → x ≠ r ∧ x ∉ W := fun x hx =>
    ⟨fun e => hx (e ▸ List.mem_cons_self ..), fun h => hx (List.mem_cons_of_mem _ h)⟩
  have hW1 : e + (r :: W).length = e + 1 + W.length := by simp only [List.length_cons]; omega
  refine ⟨τ, fun x => if x ∈ B then ρ x else π x, r :: W, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x hx hxU
    rw [G.old x hx (hsub x hxU)]
    exact if_neg fun h => hxU (G₀.sub x h)
  · intro w hw
    rcases List.mem_cons.1 hw with rfl | hw
    · exact ⟨G₀.sub _ G₀.root, by rw [hτB _ G₀.root, G₀.zero]⟩
    · exact ⟨(mem_without.1 (G.wmem w hw).1).1, (G.wmem w hw).2⟩
  · intro x hx hxW
    obtain ⟨hxr, hxW⟩ := hrW x hxW
    rcases hsplit x hx with hxB | ⟨hxB, hx'⟩
    · simp only [if_pos hxB]
      obtain ⟨c1, c2, c3⟩ := G₀.call x hxB hxr
      rw [hτB x hxB, hτB _ c1]
      exact ⟨c2, Or.inl ⟨hBH _ c1, by omega⟩⟩
    · simp only [if_neg hxB]
      exact G.call x hx' hxW
  · intro x hx y hy hxW hyW h1 h2
    obtain ⟨hxr, hxW⟩ := hrW x hxW
    obtain ⟨hyr, hyW⟩ := hrW y hyW
    rcases hsplit x hx with hxB | ⟨hxB, hx'⟩ <;> rcases hsplit y hy with hyB | ⟨hyB, hy'⟩
    · simp only [if_pos hxB, if_pos hyB] at h1
      rw [hτB x hxB, hτB y hyB] at h2
      exact G₀.inj x hxB y hyB hxr hyr h1 (by omega)
    · simp only [if_pos hxB, if_neg hyB] at h1
      exact (hlate x hxB hxr y hy' hyW h1 h2).elim
    · simp only [if_neg hxB, if_pos hyB] at h1
      exact (hlate y hyB hyr x hx' hxW h1.symm h2.symm).elim
    · simp only [if_neg hxB, if_neg hyB] at h1
      exact G.inj x hx' y hy' hxW hyW h1 h2
  · rw [hW1]; exact hGe
  · intro x hx
    have h2 : e + 1 + W.length ≤ (U.length + m * e - 1) / m + 1 := by
      have h3 := count_le (by omega : 1 ≤ m) hGe
      have h4 : (U.length + m * e) / m ≤ (U.length + m * e - 1) / m + 1 := by
        rw [← Nat.add_div_right _ (by omega : 0 < m)]
        exact div_mono m (by omega)
      omega
    rcases hsplit x hx with hxB | ⟨hxB, hx'⟩
    · rw [hτB x hxB]
      have h1 := G₀.time x hxB
      omega
    · have := G.due x hx'
      simp only [List.length_cons]
      omega
  · intro b
    obtain ⟨Z, hZ1, hZ2⟩ := G.late b
    rw [hF] at hZ1
    refine ⟨Z, hZ1, ?_⟩
    intro w hw hwW h1 h2 h3
    obtain ⟨hwr, hwW⟩ := hrW w hwW
    rcases hsplit w hw with hxB | ⟨hxB, hx'⟩
    · simp only [if_pos hxB] at h2 h3
      exact absurd (G₀.sub _ (G₀.call w hxB hwr).1) h3
    · simp only [if_neg hxB] at h2 h3 ⊢
      exact hZ2 w hx' hwW h1 h2 (hsub _ h3)
  · intro w hw hwW h2 h3
    obtain ⟨hwr, hwW⟩ := hrW w hwW
    rcases hsplit w hw with hxB | ⟨hxB, hx'⟩
    · simp only [if_pos hxB] at h2 h3
      exact absurd (G₀.sub _ (G₀.call w hxB hwr).1) h3
    · simp only [if_neg hxB] at h2 h3
      have := G.after w hx' hwW h2 (hsub _ h3)
      rwa [hF] at this
  · intro w hw hwW h2
    obtain ⟨hwr, hwW⟩ := hrW w hwW
    rcases hsplit w hw with hxB | ⟨hxB, hx'⟩
    · simp only [if_pos hxB] at h2
      exact absurd (hBH _ (G₀.call w hxB hwr).1) h2
    · simp only [if_neg hxB] at h2
      have := G.roots w hx' hwW h2
      rwa [hF] at this

/-- A plan exists for every live set. -/
theorem exists_good {H : Fin n → Prop} {ctr : Nat → Fin n} {c m p L N h : Nat}
    (S : Setup g H ctr c m p L N h) : ∀ (k : Nat) (U : List (Fin n)), U.length ≤ k → U.Nodup →
    (∀ x ∈ U, H x) → ∀ (e : Nat) (τ₀ : Fin n → Nat) (Y : List (Fin n)),
    (0 < e → h + 1 + (U.length + m * e - 1) / m ≤ N ∧
      ∀ j, j < c → ∀ x ∈ U, g.adj (ctr j) x = false) →
    Before H m L N U e τ₀ Y → ∃ τ π W, Good g H ctr c m L N h U e τ₀ τ π W := by
  have hm := S.hm
  intro k
  induction k with
  | zero =>
    intro U hk _ _ e τ₀ Y _ _
    have hU : U = [] := List.length_eq_zero_iff.1 (by omega)
    subst hU
    refine ⟨τ₀, fun x => x, [], ⟨fun _ _ _ => rfl, ?_, ?_, ?_, ?_, ?_,
      fun b => ⟨[], Nat.zero_le _, ?_⟩, ?_, ?_⟩⟩ <;> simp
  | succ k ih =>
    intro U hk hU hUH e τ₀ Y he hB
    by_cases hne : U = []
    · exact ih U (by simp [hne]) hU hUH e τ₀ Y he hB
    by_cases hlow : ∃ v ∈ U, (U.filter (g.adj v)).length + 2 ≤ m
    · obtain ⟨v, hv, hlow⟩ := hlow
      have hl := List.length_erase_of_mem hv
      have hpos := List.length_pos_of_mem hv
      have hN : (U.length + m * e - 1) / m ≤ N := by
        by_cases h0 : 0 < e
        · have := (he h0).1; omega
        · have h1 : e = 0 := by omega
          have := S.loc U hU hUH 0 S.cpos (fun j hj => absurd hj (Nat.not_lt_zero _))
          subst h1
          simp only [Nat.mul_zero, Nat.add_zero]
          omega
      have hsub : ∀ x ∈ U.erase v, x ∈ U := fun x hx => List.mem_of_mem_erase hx
      refine good_single S hU hUH hB hN hv hlow fun τ₁ Y₁ hB₁ =>
        ih (U.erase v) (by omega) (hU.erase v) (fun x hx => hUH x (hsub x hx)) e τ₁ Y₁
          (fun h0 => ⟨?_, fun j hj x hx => (he h0).2 j hj x (hsub x hx)⟩) hB₁
      have h1 := (he h0).1
      have h2 : ((U.erase v).length + m * e - 1) / m ≤ (U.length + m * e - 1) / m :=
        div_mono m (by omega)
      omega
    have hdeg : ∀ x ∈ U, m ≤ (U.filter (g.adj x)).length + 1 := fun x hx => by
      apply Classical.byContradiction
      intro h'
      exact hlow ⟨x, hx, by omega⟩
    by_cases hloc : ∃ i, i < c ∧ ∃ x ∈ U, g.adj (ctr i) x = true
    · -- the first centre with a live neighbour
      obtain ⟨i, ⟨hi, r, hr, hir⟩, hmin⟩ := exists_least hloc
      have hbef : ∀ j, j < i → ∀ x ∈ U, g.adj (ctr j) x = false := fun j hj x hx => by
        cases hb : g.adj (ctr j) x with
        | false => rfl
        | true => exact absurd (hmin j ⟨by omega, x, hx, hb⟩) (by omega)
      have h0 : e = 0 := by
        apply Classical.byContradiction
        intro h0
        have := (he (by omega)).2 i hi r hr
        rw [hir] at this
        exact absurd this (by simp)
      subst h0
      obtain ⟨B, σ, ρ, G₀, hBl⟩ := grow_block hU hr (by omega : 1 ≤ m) S.hL hdeg
      have hl := length_without hU G₀.nodup G₀.sub
      exact good_local S hU hUH hB G₀ hBl hi hir (S.loc U hU hUH i hi hbef) fun τ₁ Y₁ hB₁ =>
        ih (without U B) (by omega) (Nodup.filter _ hU) (fun x hx => hUH x (mem_without.1 hx).1)
          0 τ₁ Y₁ (fun h => absurd h (Nat.lt_irrefl _)) hB₁
    · have hall : ∀ j, j < c → ∀ x ∈ U, g.adj (ctr j) x = false := fun j hj x hx => by
        cases hb : g.adj (ctr j) x with
        | false => rfl
        | true => exact absurd ⟨j, hj, x, hx, hb⟩ hloc
      have hN : h + 1 + (U.length + m * e - 1) / m ≤ N := by
        by_cases h0 : 0 < e
        · exact (he h0).1
        · have h1 : e = 0 := by omega
          subst h1
          exact S.ext U hU hUH hall
      obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil U hne
      obtain ⟨B, σ, ρ, G₀, hBl⟩ := grow_block hU hr (by omega : 1 ≤ m) S.hL hdeg
      have hl := length_without hU G₀.nodup G₀.sub
      refine good_external S hU hUH hB G₀ hBl hN fun τ₁ Y₁ hB₁ =>
        ih (without U B) (by omega) (Nodup.filter _ hU) (fun x hx => hUH x (mem_without.1 hx).1)
          (e + 1) τ₁ Y₁ (fun _ => ⟨?_, fun j hj x hx => hall j hj x (mem_without.1 hx).1⟩) hB₁
      have hF : (without U B).length + m * (e + 1) = U.length + m * e := by
        rw [Nat.mul_succ]; omega
      rw [hF]; exact hN

end Telephone
