import Q484.JointCrystal.ManyNodeActualError
import Q484.MixedFull.ProductJet
namespace Q484.JointCrystal
open Q484.Crystal Q484.Height Q484.Readout Q484.Upper Matrix
open Q484.Smooth Q484.Arch Q484.Mixed
open scoped Classical
variable {I J G K : Type} [DecidableEq G] [Zero K] {d N : ℕ} [NeZero N]
set_option maxHeartbeats 1600000

theorem manyProduct_relabel (L : ℕ) (q : G → Fin d → ZMod N) (hq : Function.Bijective q)
    (f : (Fin d → ZMod N) → (Fin d → ℕ) → K) :
    shiftedJet (jetIndices d L) (manyNodeJetOrder L q hq) 1 f =
      productJet L (fun y => f (q y)) := by
  ext y x : 1
  simp only [productJet, shiftedJet,Matrix.of_apply,manyNodeJetOrder,
    Prod.map_fst,Prod.map_snd,Equiv.trans_apply,Equiv.prodCongr_apply,Equiv.ofBijective_apply,
    Equiv.refl_apply,Equiv.Perm.one_apply,hq.injective.eq_iff]
  split <;> simp_all

theorem manyProduct_local (L : ℕ) (f : FullGrid (Fin 2) N → (Fin d → ℕ) → K) :
    let e := globalJetOrder (FullGrid (Fin 2) N) d L
    (productJet L f).submatrix e.symm e.symm =
      shiftedJet (jetIndices d L) (Equiv.refl _) 1 f := by
  intro e
  ext y x : 1
  simp only [e, productJet, Matrix.submatrix_apply, shiftedJet, Matrix.of_apply,
    Equiv.apply_symm_apply, Equiv.refl_apply]
  split <;> simp_all

theorem manyProduct_restriction (h : Fin d ≃ Col I J) (i : I)
    (L : ℕ) (q : G → Fin d → ZMod N) (hq : Function.Bijective q)
    (f : FullGrid (Fin 2) N → (Fin d → ℕ) → K) :
    let S := jetIndices d L
    let idx := manyNodeJetOrder L q hq
    let e := globalJetOrder (FullGrid (Fin 2) N) d L
    let U := (productJet L f).submatrix e.symm e.symm
    let V := productJet L (fun y => f (curveMarkedSource h i (q y)))
    (∃ t, V = shiftedJet S idx 1 t) ∧
    (∀ y x, (idx y).1 = (idx x).1 →
      V y x = U (curveMarkedSource h i (idx y).1,(idx y).2)
        (curveMarkedSource h i (idx y).1,(idx x).2)) ∧
    (∃ t, U = shiftedJet S (Equiv.refl _) 1 t) := by
  intro S idx e U V
  have hV : V = shiftedJet S idx 1 (fun y => f (curveMarkedSource h i y)) :=
    (manyProduct_relabel L q hq (fun y => f (curveMarkedSource h i y))).symm
  have hU : U = shiftedJet S (Equiv.refl _) 1 f := manyProduct_local L f
  refine ⟨⟨_,hV⟩,?_,⟨_,hU⟩⟩
  intro y x hy
  rw [hV,hU]
  simp only [shiftedJet,Matrix.of_apply,Equiv.refl_apply,Equiv.Perm.one_apply,hy,true_and]
  split <;> simp_all

#print axioms manyProduct_restriction
end Q484.JointCrystal


