import Q484.Unnumbered.ChordParameterN6
import Q484.Curve.StollChart
namespace Q484.Unnumbered
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Curve
noncomputable section
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Lie.localAlgebra

theorem chordQuotientN6 {K : Type} [Field K] [CharZero K] (A : Over (Spec (.of K)))
    [IsIntegral A.left] (e : fieldSource K ⟶ A) (U : A.left.Opens)
    (he : pointSupport A e ∈ U) (a b x y : Γ(A.left,U))
    (hx : sectionValue U x e.left he = sectionValue U a e.left he)
    (hy : sectionValue U y e.left he = sectionValue U b e.left he)
    (hb : sectionValue U b e.left he ≠ 0) :
    ∃ V : A.left.Opens, pointSupport A e ∈ V ∧
      ∃ (h : V ≤ U) (t : Γ(A.left,V)),
      t * A.left.presheaf.map (homOfLE h).op (chordC a b x y) =
        A.left.presheaf.map (homOfLE h).op (-(x-a)*chordB a b x y) ∧
      ∀ (q : fieldSource K ⟶ A) (hq : pointSupport A q ∈ V),
        let v := fun s => sectionValue U s q.left (h hq)
        chordC (v a) (v b) (v x) (v y) ≠ 0 ∧
        sectionValue V t q.left hq =
          (-(v x-v a)*chordB (v a) (v b) (v x) (v y)) / chordC (v a) (v b) (v x) (v y) := by
  classical
  let d := chordC a b x y
  let n := -(x-a)*chordB a b x y
  have val (q : fieldSource K ⟶ A) (hq : pointSupport A q ∈ U) :
      let v := fun s => sectionValue U s q.left hq
      v d = chordC (v a) (v b) (v x) (v y) ∧
      v n = -(v x-v a)*chordB (v a) (v b) (v x) (v y) := by
    simp only [d,n,chordC,chordB,sectionValue,map_mul,map_sub,map_neg,map_add,map_pow,and_self]
  have hd : IsUnit (A.left.presheaf.germ U _ he d) := by
    have sur : Function.Surjective (stollResidue A e).toRingHom := fun c =>
      ⟨algebraMap K (stollStalk A e) c,(stollResidue A e).commutes c⟩
    letI := IsLocalHom.of_surjective (stollResidue A e).toRingHom sur
    apply isUnit_of_map_unit (stollResidue A e).toRingHom
    change IsUnit (Lie.augmentation A e (A.left.presheaf.germ U _ he d))
    have ev := (val e he).1
    dsimp only at ev
    rw [stoll_augmentation_section,ev,hx,hy]
    exact isUnit_iff_ne_zero.mpr (chordC_at _ _ hb).2
  obtain ⟨u,hu⟩ := hd.exists_right_inv
  obtain ⟨W,hw,s,hs⟩ := A.left.presheaf.exists_germ_eq (x := pointSupport A e) u
  let V := U ⊓ W
  have hv : pointSupport A e ∈ V := ⟨he,hw⟩
  letI : Nonempty V := ⟨⟨_,hv⟩⟩
  have h : V ≤ U := inf_le_left
  have k : V ≤ W := inf_le_right
  let r := A.left.presheaf.map (homOfLE h).op
  let w := A.left.presheaf.map (homOfLE k).op s
  have inv : r d * w = 1 := by
    have hg : A.left.presheaf.germ V _ hv (r d * w) = A.left.presheaf.germ V _ hv 1 := by
      unfold r w
      rw [map_mul,map_one,A.left.presheaf.germ_res_apply (homOfLE h) _ hv d,
        A.left.presheaf.germ_res_apply (homOfLE k) _ hv s,hs,hu]
    apply A.left.germToFunctionField_injective V
    rw [← A.left.algebraMap_germ_eq_germToFunctionField hv,
      ← A.left.algebraMap_germ_eq_germToFunctionField hv,hg]
  have eq : r n * w * r d = r n := by rw [mul_assoc,mul_comm w,inv,mul_one]
  refine ⟨V,hv,h,r n * w,eq,?_⟩
  intro q hq v
  have nz : sectionValue V (r d) q.left hq ≠ 0 := by
    have hi : sectionValue V (r d) q.left hq * sectionValue V w q.left hq = 1 := by
      simpa only [sectionValue,map_mul,map_one] using
        congrArg (fun z => sectionValue V z q.left hq) inv
    exact left_ne_zero_of_mul_eq_one hi
  have et : sectionValue V (r n * w) q.left hq * sectionValue V (r d) q.left hq =
      sectionValue V (r n) q.left hq := by
    simpa only [sectionValue,map_mul] using congrArg (fun z => sectionValue V z q.left hq) eq
  have ed := (sectionValue_restrict A q h d hq).trans (val q (h hq)).1
  have en := (sectionValue_restrict A q h n hq).trans (val q (h hq)).2
  unfold r at nz et
  rw [ed] at nz
  rw [ed,en] at et
  exact ⟨nz,(eq_div_iff nz).mpr et⟩
#print axioms chordQuotientN6
end
end Q484.Unnumbered



