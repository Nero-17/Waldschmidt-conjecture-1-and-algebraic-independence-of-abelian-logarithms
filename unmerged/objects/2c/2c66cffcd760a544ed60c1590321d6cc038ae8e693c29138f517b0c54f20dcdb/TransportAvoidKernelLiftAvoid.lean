import Q484.CrystalFull.TransportAvoidKernel
namespace Q484.Crystal
open Q484.CrystalFull
variable {O K k ι : Type*} [CommRing O] [IsDomain O] [Infinite O]
    [Field K] [Field k] [Finite ι] [DecidableEq K]

theorem transport_vertical_lift_avoid (f : O →+* K) (inj : Function.Injective f)
    (ρ : O →+* k) (sur : Function.Surjective ρ) (nonzero : ∃ d : O, d ≠ 0 ∧ ρ d = 0)
    (E : WeierstrassCurve K) [E.IsElliptic]
    (a : ι → AddMonoid.End E.toAffine.Point)
    (T : ι → Bool × Bool → MvPolynomial Bool K) (h : ∀ i, represents E (T i) (a i))
    (c : k) :
    ∃ b : O, ρ b = c ∧ ∀ i P, P ≠ 0 → a i P = 0 →
      affineCoords E.toAffine P true - f b ≠ 0 ∧ affineCoords E.toAffine (-P) true - f b ≠ 0 := by
  classical
  letI (i : ι) : Finite (a i).ker := finite_kernel_of_graph (h i)
  obtain ⟨u,hu⟩ := sur c
  obtain ⟨d,hd,hd'⟩ := nonzero
  have fi : Function.Injective (fun r : O => f (u+d*r)) :=
    fun _ _ e => mul_left_cancel₀ hd (add_left_cancel (inj e))
  have finite := (Set.finite_range (fun x : Σ i, (a i).ker =>
    affineCoords E.toAffine x.2.val true)).preimage fi.injOn
  obtain ⟨r,hr⟩ := finite.exists_notMem
  refine ⟨u+d*r,by rw [map_add,map_mul,hd',zero_mul,add_zero,hu],
    fun i P _ e => ⟨sub_ne_zero.mpr ?_,sub_ne_zero.mpr ?_⟩⟩
  · exact fun eq => hr ⟨⟨i,⟨P,e⟩⟩,eq⟩
  · have hn : a i (-P) = 0 := by rw [map_neg,e,neg_zero]
    exact fun eq => hr ⟨⟨i,⟨-P,hn⟩⟩,eq⟩

theorem transport_vertical_common_avoid [DecidableEq k] [Infinite k]
    (f : O →+* K) (inj : Function.Injective f)
    (ρ : O →+* k) (sur : Function.Surjective ρ) (nonzero : ∃ d : O, d ≠ 0 ∧ ρ d = 0)
    (E : WeierstrassCurve K) [E.IsElliptic] (D : WeierstrassCurve k) [D.IsElliptic]
    (a : ι → AddMonoid.End E.toAffine.Point) (β : ι → AddMonoid.End D.toAffine.Point)
    (T : ι → Bool × Bool → MvPolynomial Bool O)
    (g : ∀ i, represents E (MvPolynomial.map f ∘ T i) (a i))
    (h : ∀ i, represents D (MvPolynomial.map ρ ∘ T i) (β i)) :
    ∃ c : O, (∀ i P, P ≠ 0 → a i P = 0 →
      affineCoords E.toAffine P true - f c ≠ 0 ∧ affineCoords E.toAffine (-P) true - f c ≠ 0) ∧
      (∀ i P, P ≠ 0 → β i P = 0 →
      affineCoords D.toAffine P true - ρ c ≠ 0 ∧ affineCoords D.toAffine (-P) true - ρ c ≠ 0) := by
  obtain ⟨u,hu⟩ := transport_avoid_kernel D β _ h
  obtain ⟨c,hc,hg⟩ := transport_vertical_lift_avoid f inj ρ sur nonzero E a _ g u
  exact ⟨c,hg,by rw [hc]; exact hu⟩

#print axioms transport_vertical_common_avoid
end Q484.Crystal
