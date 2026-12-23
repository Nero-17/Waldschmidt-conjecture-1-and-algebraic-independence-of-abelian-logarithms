import Q484.Height.CMIndependence
namespace Q484.Height
variable {I E X : Type} [Fintype I] [AddCommGroup E] [TopologicalSpace X]

theorem n18_endo_dense (P : I → E) (point : (I → E) → X)
    (independent : ∀ (a : I → ℤ) (m : ℤ), m ≠ 0 →
      m • (∑ i, a i • P i) = 0 → a = 0)
    (θ θbar conjugation : E →+ E) (t d : ℤ)
    (order : (θ = 0) ∨
      (t^2 - 4*d ≠ 0 ∧ (∀ y, θbar y = t • y - θ y) ∧
      (∀ y, θ (θ y) = t • θ y - d • y) ∧
      (∀ i, conjugation (P i) = P i) ∧
      (∀ i, conjugation (θ (P i)) = θbar (P i))))
    (annihilator : ∀ Z : Set X, IsClosed Z → Z ≠ Set.univ →
      (∀ k : ℤ, point (k • P) ∈ Z) →
      ∃ (a b : I → ℤ) (m : ℤ), m ≠ 0 ∧ (θ = 0 → b = 0) ∧
        (a ≠ 0 ∨ b ≠ 0) ∧ m • (∑ i, (a i • P i + b i • θ (P i))) = 0) :
    (∀ (a b : I → ℤ) (m : ℤ), m ≠ 0 → (θ = 0 → b = 0) →
      m • (∑ i, (a i • P i + b i • θ (P i))) = 0 → a = 0 ∧ b = 0) ∧
    DenseRange (fun k : ℤ => point (k • P)) := by
  constructor
  · intro a b m hm hb h
    rcases order with hz | ⟨hd,tr,nm,fixed,conj⟩
    · exact ⟨independent a m hm (by simpa [hb hz] using h),hb hz⟩
    · exact cm_independent_mod_torsion P independent θ θbar conjugation _ hd
        (cm_discriminant θ θbar t d tr nm) fixed conj a b m hm h
  · intro x
    by_contra hx
    let Z := closure (Set.range fun k : ℤ => point (k • P))
    have hne : Z ≠ Set.univ := by
      intro he
      exact hx (show x ∈ Z by rw [he]; exact Set.mem_univ _)
    obtain ⟨a,b,m,hm,hb,hn,h⟩ := annihilator Z isClosed_closure hne
      (fun k => subset_closure ⟨k,rfl⟩)
    have eq : a = 0 ∧ b = 0 := by
      rcases order with hz | ⟨hd,tr,nm,fixed,conj⟩
      · exact ⟨independent a m hm (by simpa [hb hz] using h),hb hz⟩
      · exact cm_independent_mod_torsion P independent θ θbar conjugation _ hd
          (cm_discriminant θ θbar t d tr nm) fixed conj a b m hm h
    exact hn.elim (fun ha => ha eq.1) (fun hb => hb eq.2)
end Q484.Height
