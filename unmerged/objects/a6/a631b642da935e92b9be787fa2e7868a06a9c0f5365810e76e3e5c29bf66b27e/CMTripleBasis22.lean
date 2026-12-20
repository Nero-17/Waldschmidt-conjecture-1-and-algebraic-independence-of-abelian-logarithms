import Q484.Signed.CMTriple
namespace Q484.Signed
open Matrix MvPolynomial
universe u
section
variable {K ι κ τ : Type*} [Field K] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]

private theorem gram22 (W : Submodule K (ι → K)) (bW : Module.Basis κ K W)
    (B : LinearMap.BilinForm K (ι → K)) (C : Matrix ι κ K)
    (hc : ∀ i j, C i j = (bW j).val i) :
    (B.restrict W).Nondegenerate ↔
      (Cᵀ * LinearMap.BilinForm.toMatrix (Pi.basisFun K ι) B * C).det ≠ 0 := by
  have he : LinearMap.toMatrix bW (Pi.basisFun K ι) W.subtype = C := by
    ext i j
    simp [LinearMap.toMatrix_apply, hc]
  rw [LinearMap.BilinForm.nondegenerate_iff_det_ne_zero bW]
  have h := LinearMap.BilinForm.toMatrix_comp (b := Pi.basisFun K ι)
    (c := bW) B W.subtype W.subtype
  rw [he] at h
  rw [← h]
  rfl

end
section
variable {ι κ τ F : Type*} {K L : Type u} [Field F] [Field K] [Field L]
  [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Nonempty κ]
  [Fintype τ] [DecidableEq τ] [Nonempty τ]
  {q : ι → L} {H : Sym2 ι → L} {c d : K}
  {W U : Submodule K (ι → K)}

theorem cmSlope22 (hx : AlgebraicIndependent F (Sum.elim q H))
    (hk : Algebra.trdeg F K ≤ 1) (b : Module.Basis κ K W)
    (a : Module.Basis τ K W) (hw : cmFormValue (cmColumns b) c q H = 0)
    (hu : cmFormValue (cmColumns a) d q H = 0) : c = d := by
  by_contra hn
  obtain ⟨B,D,e,h,h',he⟩ := cm_extend_basis W b
  have hb : IsUnit B.det := by
    refine ⟨⟨B.det,D.det,?_,?_⟩,rfl⟩
    · rw [← Matrix.det_mul, h, Matrix.det_one]
    · rw [← Matrix.det_mul, h', Matrix.det_one]
  obtain ⟨v,M,hs,hm,hnm⟩ := cmSlopeSep B hb e hn
  rw [cm_restrict_congruence b he] at hm hnm
  obtain ⟨p,hp,ep,sp⟩ := cmPolynomial (L := L) b c (cmColumns b) (fun _ _ => rfl)
  obtain ⟨r,hr,er,sr⟩ := cmPolynomial (L := L) a d (cmColumns a) (fun _ _ => rfl)
  apply cm_relations_exclusion hx hk hp hr ((ep q H).trans hw) ((er q H).trans hu)
    (Sum.elim v (Sym2.lift ⟨fun i j => M i j, fun i j => hs.apply j i⟩))
  · rw [sp v M hs]
    exact hm
  · rw [sr v M hs]
    let B := (LinearMap.BilinForm.toMatrix (Pi.basisFun K ι)).symm (M + d • vecMulVec v v)
    have h := gram22 W b B (cmColumns b) (fun _ _ => rfl)
    have k := gram22 W a B (cmColumns a) (fun _ _ => rfl)
    simp only [B, LinearEquiv.apply_symm_apply] at h k
    exact k.mp (h.mpr hnm)

end
theorem cmTripleBasis22 {I F : Type*} {ι : I → Type*} {K L : Type u}
    [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L] [Algebra K L]
    [IsScalarTower F K L] [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    [∀ i, Nonempty (ι i)]
    (q : ∀ i, ι i → L) (H : ∀ i, Sym2 (ι i) → L)
    (hx : AlgebraicIndependent F (fun z : Σ i, ι i ⊕ Sym2 (ι i) =>
      Sum.elim (q z.1) (H z.1) z.2))
    (hk : Algebra.trdeg F K ≤ 1)
    {i j : I} {W : Submodule K (ι i → K)} {U : Submodule K (ι j → K)}
    {κ τ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    [Fintype τ] [DecidableEq τ] [Nonempty τ]
    (b : Module.Basis κ K W) (a : Module.Basis τ K U)
    {c d : K}
    (hw : cmFormValue (cmColumns b) c (q i) (H i) = 0)
    (hu : cmFormValue (cmColumns a) d (q j) (H j) = 0) :
    (⟨i,W,c⟩ : Σ k, Submodule K (ι k → K) × K) = ⟨j,U,d⟩ := by
  by_cases hij : i = j
  · subst j
    have hi : AlgebraicIndependent F (Sum.elim (q i) (H i)) :=
      hx.comp (Sigma.mk i) (by intro x y h; simpa using h)
    have hW := le_antisymm (cm_exception_le hi hk b a hw hu) (cm_exception_le hi hk a b hu hw)
    subst U
    have hc := cmSlope22 hi hk b a hw hu
    subst d
    rfl
  · let e : ((ι i ⊕ Sym2 (ι i)) ⊕ (ι j ⊕ Sym2 (ι j))) →
        (Σ k, ι k ⊕ Sym2 (ι k)) := Sum.elim (fun z => ⟨i,z⟩) (fun z => ⟨j,z⟩)
    have he : Function.Injective e := by
      rintro (x | x) (y | y) h <;> simp [e, hij, Ne.symm hij] at h ⊢ <;> assumption
    have hpair : AlgebraicIndependent F
        (Sum.elim (Sum.elim (q i) (H i)) (Sum.elim (q j) (H j))) := by
      convert hx.comp e he using 1
      funext z
      cases z <;> rfl
    exact (cm_exception_blocks hpair hk _ _ hw hu).elim

#print axioms cmTripleBasis22
end Q484.Signed


