import Q484.Geometry.AffineEval

open CategoryTheory AlgebraicGeometry Q484.Geometry
namespace Q484.Projection
noncomputable section
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

private theorem n6LocRestrictConstant {K : Type} [Field K] (A : Over (Spec (.of K)))
    {U V : A.left.Opens} (h : V ≤ U) (a : K) :
    A.left.presheaf.map (homOfLE h).op (algebraMap K Γ(A.left,U) a) =
      algebraMap K Γ(A.left,V) a := by
  have eq : ((Scheme.ΓSpecIso (.of K)).inv ≫ A.hom.appLE ⊤ U (by simp)) ≫
      A.left.presheaf.map (homOfLE h).op =
      (Scheme.ΓSpecIso (.of K)).inv ≫ A.hom.appLE ⊤ V (by simp) := by
    rw [Category.assoc, Scheme.Hom.appLE_map]
  exact ConcreteCategory.congr_hom eq a

/-- On the original affine chart, restriction is the localization map.
The constants on the localization are induced through the original chart. -/
theorem n6OriginalDeltaLocalization {K H : Type} [Field K] {m : ℕ}
    (A : Over (Spec (.of K))) {U' : A.left.Opens} (hU : IsAffineOpen U')
    (δ' : Γ(A.left,U')) (t : H → Γ(A.left,U')) (w : Fin m → Γ(A.left,U'))
    (u : Γ(A.left,A.left.basicOpen δ')) :
    let D := A.left.basicOpen δ'
    let ρ := A.left.presheaf.map (homOfLE (A.left.basicOpen_le δ')).op
    let incB := algebraMap Γ(A.left,U') (Localization.Away δ')
    letI := (incB.comp (algebraMap K Γ(A.left,U'))).toAlgebra
    let G := Sum.elim (fun i => ρ (t i)) (Sum.elim (fun j => ρ (w j)) (fun _ : Unit => u))
    let z : Localization.Away δ' := IsLocalization.Away.invSelf δ'
    let F := Sum.elim (fun i => incB (t i)) (Sum.elim (fun j => incB (w j)) (fun _ : Unit => z))
    ρ δ' * u = 1 → Function.Surjective (MvPolynomial.aeval (R := K) G) →
    ∃ θ : Γ(A.left,D) ≃ₐ[K] Localization.Away δ',
      (∀ r, θ (ρ r) = incB r) ∧
      (∀ i, θ (G (.inl i)) = incB (t i)) ∧
      (∀ j, θ (G (.inr (.inl j))) = incB (w j)) ∧
      θ (G (.inr (.inr ()))) = z ∧
      (∀ i, θ (G i) = F i) ∧
      Function.Surjective (MvPolynomial.aeval (R := K) F) := by
  intro D ρ incB G z F hu hG
  letI : Algebra K (Localization.Away δ') :=
    (incB.comp (algebraMap K Γ(A.left,U'))).toAlgebra
  letI := hU.isLocalization_basicOpen δ'
  let e := IsLocalization.algEquiv (Submonoid.powers δ')
    Γ(A.left,A.left.basicOpen δ') (Localization.Away δ')
  have er (r : Γ(A.left,U')) : e (ρ r) = incB r := e.commutes r
  let θ : Γ(A.left,D) ≃ₐ[K] Localization.Away δ' :=
    { e.toRingEquiv with
      commutes' := by
        intro a
        change e (algebraMap K Γ(A.left,A.left.basicOpen δ') a) =
          incB (algebraMap K Γ(A.left,U') a)
        exact (congrArg e (n6LocRestrictConstant A (A.left.basicOpen_le δ') a)).symm.trans
          (er _) }
  have hr (r : Γ(A.left,U')) : θ (ρ r) = incB r := er r
  have hz : θ u = z := by
    have hl : θ u * incB δ' = 1 := by
      rw [mul_comm, ← hr, ← map_mul, hu, map_one]
    exact left_inv_eq_right_inv hl (IsLocalization.Away.mul_invSelf δ')
  have hF : ∀ i, θ (G i) = F i := by
    rintro (i | (j | k))
    · exact hr (t i)
    · exact hr (w j)
    · exact hz
  refine ⟨θ, hr, fun i => hr (t i), fun j => hr (w j), hz, hF, ?_⟩
  intro y
  obtain ⟨s, rfl⟩ := θ.surjective y
  obtain ⟨p, rfl⟩ := hG s
  refine ⟨p, ?_⟩
  have h : (fun i => θ.toAlgHom (G i)) = F := funext hF
  exact (show θ.toAlgHom (MvPolynomial.aeval G p) = MvPolynomial.aeval F p by
    rw [MvPolynomial.comp_aeval_apply, h]).symm

#print axioms n6OriginalDeltaLocalization
end
end Q484.Projection
