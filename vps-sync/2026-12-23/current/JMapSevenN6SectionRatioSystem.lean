import JMapSevenN6SectionBasisBasicOpen

open CategoryTheory AlgebraicGeometry
namespace Q484.Projection
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 4096

variable {X : Scheme.{0}} (L : X.Modules) {I : Type} (t : I → Γ(L,⊤))

def n6SectionRatio (j k : I) : Γ(X,n6SectionStalkOpen L (t j)) :=
  (n6SectionBasisEquiv L (t j) _ le_rfl).symm
    (n6SectionValue L (t k) (n6SectionStalkOpen L (t j)))

abbrev n6SectionRatioRes (j k : I) {W : X.Opens} (hj : W ≤ n6SectionStalkOpen L (t j)) :
    Γ(X,W) := X.presheaf.map (homOfLE hj).op (n6SectionRatio L t j k)

theorem n6SectionRatio_res (j k : I) {W : X.Opens} (hj : W ≤ n6SectionStalkOpen L (t j)) :
    n6SectionRatioRes L t j k hj =
      (n6SectionBasisEquiv L (t j) W hj).symm (n6SectionValue L (t k) W) := by
  have e := n6SectionCoordinate_res L (t j) le_rfl hj
    (n6SectionValue L (t k) (n6SectionStalkOpen L (t j)))
  rw [n6SectionValue_res] at e
  exact e.symm

theorem n6SectionRatio_smul (j k : I) {W : X.Opens} (hj : W ≤ n6SectionStalkOpen L (t j)) :
    n6SectionRatioRes L t j k hj • n6SectionValue L (t j) W = n6SectionValue L (t k) W := by
  rw [n6SectionRatio_res, ← n6SectionBasisEquiv_apply L (t j) W hj,
    LinearEquiv.apply_symm_apply]

theorem n6SectionRatio_diag (j : I) : n6SectionRatio L t j j = 1 := by
  let D := n6SectionStalkOpen L (t j)
  apply (n6SectionBasisEquiv L (t j) D le_rfl).injective
  unfold n6SectionRatio
  rw [LinearEquiv.apply_symm_apply, n6SectionBasisEquiv_apply, one_smul]

theorem n6SectionRatio_mul (j k l : I) {W : X.Opens}
    (hj : W ≤ n6SectionStalkOpen L (t j)) (hk : W ≤ n6SectionStalkOpen L (t k)) :
    n6SectionRatioRes L t j k hj * n6SectionRatioRes L t k l hk =
      n6SectionRatioRes L t j l hj := by
  apply (n6SectionBasisEquiv L (t j) W hj).injective
  rw [n6SectionBasisEquiv_apply, n6SectionBasisEquiv_apply, mul_comm, mul_smul,
    n6SectionRatio_smul, n6SectionRatio_smul, n6SectionRatio_smul]

theorem n6SectionRatioSystem :
    (∀ j k, X.basicOpen (n6SectionRatio L t j k) =
      n6SectionStalkOpen L (t j) ⊓ n6SectionStalkOpen L (t k)) ∧
    (∀ j, n6SectionRatio L t j j = 1) ∧
    (∀ j k (W : X.Opens) (hj : W ≤ n6SectionStalkOpen L (t j)),
      n6SectionRatioRes L t j k hj =
        (n6SectionBasisEquiv L (t j) W hj).symm (n6SectionValue L (t k) W)) ∧
    (∀ j k (W : X.Opens) (hj : W ≤ n6SectionStalkOpen L (t j))
        (hk : W ≤ n6SectionStalkOpen L (t k)),
      n6SectionRatioRes L t j j hj = 1 ∧
      n6SectionRatioRes L t j k hj * n6SectionRatioRes L t k j hk = 1 ∧
      n6SectionRatioRes L t k j hk * n6SectionRatioRes L t j k hj = 1 ∧
      ∀ l, n6SectionRatioRes L t j k hj * n6SectionRatioRes L t k l hk =
        n6SectionRatioRes L t j l hj) ∧
    (∀ (i : I) (h : Γ(L,⊤)), t i = h →
      ∀ k (W : X.Opens) (hi : W ≤ n6SectionStalkOpen L (t i)),
        n6SectionRatioRes L t i k hi • n6SectionValue L h W = n6SectionValue L (t k) W) := by
  refine ⟨fun j k => (n6SectionBasisBasicOpen L (t k) (t j) _ le_rfl).symm,
    n6SectionRatio_diag L t, fun j k _ hj => n6SectionRatio_res L t j k hj, ?_, ?_⟩
  · intro j k W hj hk
    have diag : n6SectionRatioRes L t j j hj = 1 := by
      unfold n6SectionRatioRes
      rw [n6SectionRatio_diag, map_one]
    have inv := (n6SectionRatio_mul L t j k j hj hk).trans diag
    exact ⟨diag,inv,(mul_comm _ _).trans inv,fun l => n6SectionRatio_mul L t j k l hj hk⟩
  · rintro i h rfl k W hi
    exact n6SectionRatio_smul L t i k hi

#print axioms n6SectionRatioSystem
end
end Q484.Projection
