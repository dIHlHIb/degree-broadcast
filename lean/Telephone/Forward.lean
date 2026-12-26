import Telephone.Tree
/-!
Forwarding along the tree, and the execution of a plan.

The retained vertices `R` form a subtree. In phase `t` the retained vertices at distance `t` are
called by their parents: those with slot 0 in the base round of the phase, the others in the
additional rounds of the phase, one slot per round. The list `X` holds the phase of every
additional round.
-/
namespace Telephone
variable {n : Nat} {g : Graph n} {s : Fin n} {dep : Fin n → Nat} {par : Fin n → Fin n}

structure Fwd (s : Fin n) (dep : Fin n → Nat) (par : Fin n → Fin n)
    (R : Fin n → Prop) (slot : Fin n → Nat) (X : List Nat) : Prop where
  root : R s
  closed : ∀ v, R v → v ≠ s → R (par v)
  sib : ∀ v w, R v → R w → v ≠ s → w ≠ s → par v = par w → slot v = slot w → v = w
  bound : ∀ v, R v → v ≠ s → slot v ≤ X.count (dep v)

/-- One more target costs at most one additional round. -/
theorem add_target (D : Dist g s dep par) {R : Fin n → Prop} {slot : Fin n → Nat} {X : List Nat}
    (F : Fwd s dep par R slot X) (k : Nat) : ∀ v, dep v = k →
    ∃ R' slot' X', Fwd s dep par R' slot' X' ∧ (∀ x, R x → R' x) ∧ R' v ∧
      X'.length ≤ X.length + 1 ∧ (¬ R v → ∀ w, R' w → w ≠ s → par w ≠ v) := by
  classical
  induction k with
  | zero =>
    intro v hv
    have := D.zero v hv
    subst this
    exact ⟨R, slot, X, F, fun _ h => h, F.root, Nat.le_succ _, fun h => absurd F.root h⟩
  | succ k ih =>
    intro v hv
    by_cases hR : R v
    · exact ⟨R, slot, X, F, fun _ h => h, hR, Nat.le_succ _, fun h => absurd hR h⟩
    have hvs : v ≠ s := fun e => hR (e ▸ F.root)
    have hpv := D.par_dep v hvs
    have hpne : par v ≠ v := fun e => by rw [e] at hpv; omega
    by_cases hp : R (par v)
    · -- the parent is there: a new slot, one additional round
      refine ⟨fun x => R x ∨ x = v,
        fun x => if x = v then X.count (dep v) + 1 else slot x, dep v :: X,
        ⟨Or.inl F.root, ?_, ?_, ?_⟩, fun x h => Or.inl h, Or.inr rfl, by simp, ?_⟩
      · rintro x (hx | rfl) hxs
        · exact Or.inl (F.closed x hx hxs)
        · exact Or.inl hp
      · have key : ∀ x, R x → x ≠ s → par x = par v → slot x ≠ X.count (dep v) + 1 := by
          intro x hx hxs hpx e
          have h1 := F.bound x hx hxs
          have h2 := D.par_dep x hxs
          rw [hpx, hpv] at h2
          rw [← h2] at h1
          omega
        rintro x y (hx | rfl) (hy | rfl) hxs hys hpp hss
        · have h1 : x ≠ v := fun e => hR (e ▸ hx)
          have h2 : y ≠ v := fun e => hR (e ▸ hy)
          simp only [h1, h2, if_false] at hss
          exact F.sib x y hx hy hxs hys hpp hss
        · have h1 : x ≠ y := fun e => hR (e ▸ hx)
          simp only [h1, if_false, if_true] at hss
          exact absurd hss (key x hx hxs hpp)
        · have h1 : y ≠ x := fun e => hR (e ▸ hy)
          simp only [h1, if_false, if_true] at hss
          exact absurd hss.symm (key y hy hys hpp.symm)
        · rfl
      · rintro x (hx | rfl) hxs
        · have h1 : x ≠ v := fun e => hR (e ▸ hx)
          simp only [h1, if_false]
          have := F.bound x hx hxs
          rw [List.count_cons]
          omega
        · simp
      · rintro _ x (hx | rfl) hxs e
        · exact hR (e ▸ F.closed x hx hxs)
        · exact hpne e
    · -- first the parent, which has no retained child yet
      obtain ⟨R', slot', X', F', hsub, hpR, hlen, hchild⟩ := ih (par v) (by omega)
      have hch := hchild hp
      have hR' : ¬ R' v := fun h => hch v h hvs rfl
      refine ⟨fun x => R' x ∨ x = v, fun x => if x = v then 0 else slot' x, X',
        ⟨Or.inl F'.root, ?_, ?_, ?_⟩, fun x h => Or.inl (hsub x h), Or.inr rfl, hlen, ?_⟩
      · rintro x (hx | rfl) hxs
        · exact Or.inl (F'.closed x hx hxs)
        · exact Or.inl hpR
      · rintro x y (hx | rfl) (hy | rfl) hxs hys hpp hss
        · have h1 : x ≠ v := fun e => hR' (e ▸ hx)
          have h2 : y ≠ v := fun e => hR' (e ▸ hy)
          simp only [h1, h2, if_false] at hss
          exact F'.sib x y hx hy hxs hys hpp hss
        · exact absurd hpp (hch x hx hxs)
        · exact absurd hpp.symm (hch y hy hys)
        · rfl
      · rintro x (hx | rfl) hxs
        · have h1 : x ≠ v := fun e => hR' (e ▸ hx)
          simp only [h1, if_false]
          exact F'.bound x hx hxs
        · simp
      · rintro _ x (hx | rfl) hxs e
        · exact hR' (e ▸ F'.closed x hx hxs)
        · exact hpne e

/-- `anc par j v` is the ancestor `j` steps above `v`. -/
def anc (par : Fin n → Fin n) : Nat → Fin n → Fin n
  | 0, v => v
  | j + 1, v => par (anc par j v)

theorem dep_anc (D : Dist g s dep par) (z : Fin n) (j : Nat) (hj : j ≤ dep z) :
    dep (anc par j z) + j = dep z := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h1 := ih (by omega)
    have : anc par j z ≠ s := fun e => by rw [e, D.root] at h1; omega
    have := D.par_dep _ this
    simp only [anc]
    omega

/-- The path to one vertex `z` needs no additional round, every further target at most one. -/
theorem exists_fwd (D : Dist g s dep par) (z : Fin n) (W : List (Fin n)) :
    ∃ R slot X, Fwd s dep par R slot X ∧ (∀ j, j ≤ dep z → R (anc par j z)) ∧ (∀ w ∈ W, R w) ∧
      X.length ≤ W.length := by
  induction W with
  | nil =>
    have hroot : anc par (dep z) z = s := by
      have := dep_anc D z (dep z) (Nat.le_refl _)
      exact D.zero _ (by omega)
    refine ⟨fun x => ∃ j, j ≤ dep z ∧ x = anc par j z, fun _ => 0, [],
      ⟨⟨dep z, Nat.le_refl _, hroot.symm⟩, ?_, ?_, fun _ _ _ => Nat.zero_le _⟩,
      fun j hj => ⟨j, hj, rfl⟩, by simp, by simp⟩
    · rintro v ⟨j, hj, rfl⟩ hs
      have hne : j ≠ dep z := fun e => hs (by rw [e]; exact hroot)
      exact ⟨j + 1, by omega, rfl⟩
    · rintro v w ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩ hv hw hp _
      have h1 := dep_anc D z i hi
      have h2 := dep_anc D z j hj
      have h3 := D.par_dep _ hv
      have h4 := D.par_dep _ hw
      rw [hp] at h3
      have : i = j := by omega
      rw [this]
  | cons w W ih =>
    obtain ⟨R, slot, X, F, h1, h2, h3⟩ := ih
    obtain ⟨R', slot', X', F', g1, g2, g3, _⟩ := add_target D F (dep w) w rfl
    refine ⟨R', slot', X', F', fun j hj => g1 _ (h1 j hj), ?_, by simp only [List.length_cons]; omega⟩
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact g2
    · exact g1 _ (h2 x hx)

theorem count_split_gt (X : List Nat) (t : Nat) :
    (X.filter (fun x => decide (t < x))).length =
      X.count (t + 1) + (X.filter (fun x => decide (t + 1 < x))).length := by
  induction X with
  | nil => rfl
  | cons a X ih =>
    rw [List.count_cons]
    by_cases h1 : t < a
    · by_cases h2 : t + 1 < a
      · have h3 : ¬ a = t + 1 := by omega
        simp [List.filter_cons, h1, h2, h3, ih]; omega
      · have h3 : a = t + 1 := by omega
        subst h3
        simp [List.filter_cons, ih]; omega
    · have h2 : ¬ t + 1 < a := by omega
      have h3 : ¬ a = t + 1 := by omega
      simp [List.filter_cons, h1, h2, h3, ih]

/-- A plan for the vertices of `H`: the vertex `v` is to have the message by the end of base round
`τ v`, called by `π v` in that round, or (if `W v`) by the forwarding. If no caller has two calls in
the same round, callers in `H` are due earlier, and callers outside `H` are closer to `s` than the
forwarding front, then forwarding and plan run together in `T` base rounds and `X.length`
additional ones. -/
theorem execute (D : Dist g s dep par) {R : Fin n → Prop} {slot : Fin n → Nat} {X : List Nat}
    (F : Fwd s dep par R slot X) (H W : Fin n → Prop) (τ : Fin n → Nat) (π : Fin n → Fin n)
    (h T : Nat) (hmax : ∀ v, dep v ≤ h) (hT : h ≤ T) (hC : ∀ v, ¬ H v → R v)
    (hτ : ∀ v, H v → τ v ≤ T) (hW : ∀ v, H v → W v → R v ∧ τ v = h + 1)
    (hcall : ∀ v, H v → ¬ W v → g.adj (π v) v = true ∧
      ((H (π v) ∧ τ (π v) < τ v) ∨ (¬ H (π v) ∧ dep (π v) + 2 ≤ τ v)))
    (hinj : ∀ v w, H v → H w → ¬ W v → ¬ W w → π v = π w → τ v = τ w → v = w) :
    Within g (T + X.length) [s] := by
  -- a vertex due in round `t` has distance less than `t`
  have hdep : ∀ t v, H v → τ v = t → dep v + 1 ≤ t := by
    intro t
    induction t using Nat.strongRecOn with
    | _ t ih =>
      intro v hv ht
      by_cases hw : W v
      · have := (hW v hv hw).2
        have := hmax v
        omega
      · obtain ⟨ha, hc⟩ := hcall v hv hw
        have he := D.edge _ _ ha
        rcases hc with ⟨h1, h2⟩ | ⟨_, h2⟩
        · have := ih _ (by omega) (π v) h1 rfl
          omega
        · omega
  have hdep2 : ∀ v, H v → ¬ W v → dep (π v) + 2 ≤ τ v := by
    intro v hv hw
    rcases (hcall v hv hw).2 with ⟨h1, h2⟩ | ⟨_, h2⟩
    · have := hdep _ (π v) h1 rfl
      omega
    · exact h2
  let Inv : Nat → List (Fin n) → Prop := fun t K =>
    ∀ x, (R x ∧ dep x ≤ t) ∨ (H x ∧ τ x ≤ t) → x ∈ K
  -- the additional rounds of phase `t + 1`
  have slots : ∀ t m, (∀ K, Inv (t + 1) K → Within g m K) → ∀ e j K, j + e = X.count (t + 1) →
      (∀ x, R x ∧ dep x ≤ t → x ∈ K) → (∀ x, H x ∧ τ x ≤ t + 1 → x ∈ K) →
      (∀ x, R x → dep x = t + 1 → slot x ≤ j → x ∈ K) → Within g (m + e) K := by
    intro t m next e
    induction e with
    | zero =>
      intro j K hj h1 h2 h3
      apply next
      rintro x (⟨hx, hd⟩ | hx)
      · by_cases hd' : dep x ≤ t
        · exact h1 x ⟨hx, hd'⟩
        · have hxs : x ≠ s := fun e => by rw [e, D.root] at hd'; omega
          have hb := F.bound x hx hxs
          have hd2 : dep x = t + 1 := by omega
          rw [hd2] at hb
          exact h3 x hx hd2 (by omega)
      · exact h2 x hx
    | succ e ih =>
      intro j K hj h1 h2 h3
      apply within_step (fun u v => R v ∧ dep v = t + 1 ∧ slot v = j + 1 ∧ u = par v)
      · rintro u v ⟨hv, hd, _, rfl⟩
        have hvs : v ≠ s := fun e => by rw [e, D.root] at hd; omega
        have := D.par_dep v hvs
        exact h1 _ ⟨F.closed v hv hvs, by omega⟩
      · rintro u v ⟨hv, hd, _, rfl⟩
        exact D.par_adj v fun e => by rw [e, D.root] at hd; omega
      · rintro u v w ⟨hv, hd, hs, rfl⟩ ⟨hw, hd', hs', hp⟩
        exact F.sib v w hv hw (fun e => by rw [e, D.root] at hd; omega)
          (fun e => by rw [e, D.root] at hd'; omega) hp (by omega)
      · intro K' hK hC'
        refine ih (j + 1) K' (by omega) (fun x hx => hK x (h1 x hx)) (fun x hx => hK x (h2 x hx)) ?_
        intro x hx hd hs
        by_cases hj' : slot x ≤ j
        · exact hK x (h3 x hx hd hj')
        · exact hC' (par x) x ⟨hx, hd, by omega, rfl⟩
  have main : ∀ m t K, t + m = T → Inv t K →
      Within g (m + (X.filter (fun x => decide (t < x))).length) K := by
    intro m
    induction m with
    | zero =>
      intro t K ht hI
      apply within_done
      intro v
      apply hI
      by_cases hv : H v
      · exact Or.inr ⟨hv, by have := hτ v hv; omega⟩
      · exact Or.inl ⟨hC v hv, by have := hmax v; omega⟩
    | succ m ih =>
      intro t K ht hI
      have step : Within g ((m + (X.filter (fun x => decide (t + 1 < x))).length)
          + X.count (t + 1) + 1) K := by
        apply within_step (fun u v => (R v ∧ dep v = t + 1 ∧ slot v = 0 ∧ u = par v) ∨
          (H v ∧ ¬ W v ∧ τ v = t + 1 ∧ u = π v))
        · rintro u v (⟨hv, hd, _, rfl⟩ | ⟨hv, hw, hd, rfl⟩)
          · have hvs : v ≠ s := fun e => by rw [e, D.root] at hd; omega
            have := D.par_dep v hvs
            exact hI _ (Or.inl ⟨F.closed v hv hvs, by omega⟩)
          · have h2 := hdep2 v hv hw
            rcases (hcall v hv hw).2 with ⟨h1, h3⟩ | ⟨h1, _⟩
            · exact hI _ (Or.inr ⟨h1, by omega⟩)
            · exact hI _ (Or.inl ⟨hC _ h1, by omega⟩)
        · rintro u v (⟨hv, hd, _, rfl⟩ | ⟨hv, hw, hd, rfl⟩)
          · exact D.par_adj v fun e => by rw [e, D.root] at hd; omega
          · exact (hcall v hv hw).1
        · have clash : ∀ v w, dep v = t + 1 → H w → ¬ W w → τ w = t + 1 → par v ≠ π w := by
            intro v w hd hw hw' hd' e
            have h1 := D.par_dep v fun e => by rw [e, D.root] at hd; omega
            have h2 := hdep2 w hw hw'
            rw [← e] at h2
            omega
          rintro u v w (⟨hv, hd, hs, rfl⟩ | ⟨hv, hw1, hd, rfl⟩) (⟨hw, hd', hs', hp⟩ | ⟨hw, hw2, hd', hp⟩)
          · exact F.sib v w hv hw (fun e => by rw [e, D.root] at hd; omega)
              (fun e => by rw [e, D.root] at hd'; omega) hp (by omega)
          · exact absurd hp (clash v w hd hw hw2 hd')
          · exact absurd hp.symm (clash w v hd' hv hw1 hd)
          · exact hinj v w hv hw hw1 hw2 hp (by omega)
        · intro K' hK hC'
          refine slots t _ (fun K'' h'' => ih (t + 1) K'' (by omega) h'') (X.count (t + 1)) 0 K'
            (by omega) (fun x hx => hK x (hI x (Or.inl hx))) ?_ ?_
          · rintro x ⟨hx, hd⟩
            by_cases hd' : τ x ≤ t
            · exact hK x (hI x (Or.inr ⟨hx, hd'⟩))
            · by_cases hw : W x
              · have h1 := hW x hx hw
                have h2 := hmax x
                exact hK x (hI x (Or.inl ⟨h1.1, by omega⟩))
              · exact hC' (π x) x (Or.inr ⟨hx, hw, by omega, rfl⟩)
          · intro x hx hd hs
            exact hC' (par x) x (Or.inl ⟨hx, hd, by omega, rfl⟩)
      rw [count_split_gt X t]
      exact step.mono (by omega)
  have := main T 0 [s] (by omega) (by
    rintro x (⟨_, hd⟩ | ⟨hx, hd⟩)
    · exact List.mem_singleton.2 (D.zero x (by omega))
    · have := hdep _ x hx rfl
      omega)
  refine this.mono ?_
  have := List.length_filter_le (fun x => decide (0 < x)) X
  omega

end Telephone
