import Q484.CrystalFull.TransportTorsorJointSpecial27
namespace Q484.Crystal.NeroFirstCopy
theorem firstJointAdjoin27 {O κ R M : Type*}
    [CommRing O] [CommRing κ] [CommRing R] [CommRing M] [Algebra κ M]
    (ρ : O →+* κ) (sur : Function.Surjective ρ) (ι : O → R)
    (X Y : M) (f : R →+* Algebra.adjoin κ ({X,Y} : Set M))
    (sc : ∀ c, (f (ι c)).val = algebraMap κ M (ρ c))
    (x y : R) (hx : (f x).val = X) (hy : (f y).val = Y) :
    Function.Surjective f := by
  intro a
  have lift : ∀ z ∈ Algebra.adjoin κ ({X,Y} : Set M), ∃ r : R, (f r).val = z := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z h =>
      rcases Set.mem_insert_iff.mp h with h | h
      · exact ⟨x,hx.trans h.symm⟩
      · exact ⟨y,hy.trans (Set.mem_singleton_iff.mp h).symm⟩
    | algebraMap c =>
      obtain ⟨d,rfl⟩ := sur c
      exact ⟨ι d,sc d⟩
    | add a b _ _ ha hb =>
      obtain ⟨u,hu⟩ := ha
      obtain ⟨v,hv⟩ := hb
      refine ⟨u+v,?_⟩
      rw [map_add]
      exact congrArg₂ (· + ·) hu hv
    | mul a b _ _ ha hb =>
      obtain ⟨u,hu⟩ := ha
      obtain ⟨v,hv⟩ := hb
      refine ⟨u*v,?_⟩
      rw [map_mul]
      exact congrArg₂ (· * ·) hu hv
  obtain ⟨r,hr⟩ := lift a.val a.property
  exact ⟨r,Subtype.ext hr⟩

theorem firstJointReduction27 {O M κ K : Type*}
    [CommRing O] [Field M] [Field κ] [Field K] [Algebra O M] [Algebra κ K]
    (ρ : O →+* κ) (sur : Function.Surjective ρ)
    (R S : Subalgebra O M) (X Y : K) (hY : Y ≠ 0)
    (f : R →+* Algebra.adjoin κ ({X,Y} : Set K))
    (g : S →+* Algebra.adjoin κ ({X/Y,Y⁻¹} : Set K))
    (x y : R) (t z : S) (ht : t.val = x.val / y.val) (hz : z.val = y.val⁻¹)
    (hc : ∀ u, (f (algebraMap O R u)).val = algebraMap κ K (ρ u))
    (hfx : (f x).val = X) (hfy : (f y).val = Y)
    (compat : ∀ (n : ℕ) (a : R) (b : S), a.val = y.val^n*b.val →
      (f a).val = Y^n*(g b).val) :
    Function.Surjective f ∧ Function.Surjective g ∧
    (g t).val = X/Y ∧ (g z).val = Y⁻¹ ∧
    ∀ u, (g (algebraMap O S u)).val = algebraMap κ K (ρ u) := by
  have hy : y.val ≠ 0 := by
    intro h
    have hzero : y = 0 := Subtype.ext h
    apply hY
    rw [← hfy,hzero,map_zero]
    rfl
  have gt : (g t).val = X / Y := by
    have h := compat 1 x t (by rw [ht,pow_one,mul_comm,div_mul_cancel₀ _ hy])
    rw [hfx,pow_one] at h
    exact (eq_div_iff hY).2 ((mul_comm _ _).trans h.symm)
  have gz : (g z).val = Y⁻¹ := by
    have h := compat 1 1 z (by rw [hz,pow_one,mul_inv_cancel₀ hy]; rfl)
    rw [map_one,pow_one] at h
    change (1 : K) = Y * (g z).val at h
    refine Eq.trans ?_ (one_div Y)
    exact (eq_div_iff hY).2 ((mul_comm _ _).trans h.symm)
  have gc (u : O) : (g (algebraMap O S u)).val = algebraMap κ K (ρ u) := by
    have h := compat 0 (algebraMap O R u) (algebraMap O S u)
      (by rw [pow_zero,one_mul]; rfl)
    rw [pow_zero,one_mul] at h
    exact h.symm.trans (hc u)
  exact ⟨firstJointAdjoin27 ρ sur (algebraMap O R) X Y f hc x y hfx hfy,
    firstJointAdjoin27 ρ sur (algebraMap O S) (X/Y) Y⁻¹ g gc t z gt gz,gt,gz,gc⟩
#print axioms firstJointReduction27
end Q484.Crystal.NeroFirstCopy
