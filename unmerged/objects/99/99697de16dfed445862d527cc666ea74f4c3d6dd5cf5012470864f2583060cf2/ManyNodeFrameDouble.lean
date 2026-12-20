import Q484.JointCrystal.ManyNodeFrameGalois
import Q484.JointCrystal.ManyNodeCenterTranslate
import Q484.HeightFull.MarkedDeletion
namespace Q484.JointCrystal
open Q484.Height.ComplexFactor Q484.Height Q484.Height.MarkedProjection Q484.FourierCut Q484.Crystal Q484.Upper
open scoped Classical
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
variable {I E A₀ A₁ F K : Type} [LinearOrder I] [AddCommGroup E] [AddCommGroup A₀] [AddCommGroup A₁]
    [Field K] [Field F] [Algebra K F] [DistribMulAction (F ≃ₐ[K] F) E]
    [DistribMulAction (F ≃ₐ[K] F) A₀] [DistribMulAction (F ≃ₐ[K] F) A₁] {N : ℕ} [NeZero N]
    (P₀ Q : E) (hQ : N • Q = P₀) (fixed : ∀ g : F ≃ₐ[K] F, g • P₀ = P₀)
    (basis : killedBy N E ≃+ TorsionCoords I N)
    (β₀ : killedBy N A₀ ≃+ ZMod N × ZMod N)
    (β : killedBy N A₁ ≃+ ZMod N × ZMod N)
    {d : ℕ} [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (idx : Fin d ≃ Col I (PairIndex I))
local notation "G" => (Fin d → ZMod N)
local notation "Lab" => Labels (upperMarks (I := I))

def manyNodeDoubleRows {T : Type} (f : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → T)
    (x : G) : T :=
  let y := curveModelDecode N P₀ Q hQ basis β₀ β (x ∘ idx.symm)
  f (x (idx.symm .scalar)) (curveModelMarked N P₀ y.1) (fun j => (y.2.1 j).val) (fun j => (y.2.2 j).val)

theorem manyNodeDoubleRows_act {T : Type} (f : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → T)
    (g : F ≃ₐ[K] F) (x : G) :
    let act := columnProduct (columnLinear N P₀ Q hQ fixed basis) (doublePure N β₀ β)
    let M := curveBoxMatrix idx act g
    let rows := manyNodeDoubleRows P₀ Q hQ basis β₀ β idx (T:=T)
    rows f (curveBoxTransport M.val M.isUnit x) =
      rows (fun r z a b => f r (g • z) (fun j => g • a j) (fun j => g • b j)) x := by
  intro act M rows
  have hh := curveBoxTransport_col idx act g (x ∘ idx.symm)
  rw [show (x ∘ idx.symm) ∘ idx = x from funext fun j => congrArg x (idx.symm_apply_apply j)] at hh
  have hp : curveBoxTransport M.val M.isUnit x ∘ idx.symm = act g (x ∘ idx.symm) := by
    rw [show curveBoxTransport M.val M.isUnit x = _ from hh,Function.comp_assoc,idx.self_comp_symm,Function.comp_id]
  have hs : curveBoxTransport M.val M.isUnit x (idx.symm .scalar) = x (idx.symm .scalar) := by
    refine (congrFun hp .scalar).trans ?_
    change (columnSplit I N (act g (x ∘ idx.symm))).1.1 = _
    unfold act
    rw [columnProduct_fst,columnLinear_apply,column_formula]
    rfl
  dsimp only [rows,manyNodeDoubleRows]
  rw [hs,hp]
  unfold act
  rw [curveModelDecode_act]
  simp only [curveModelTranslate,← curveModelMarked_act]
  rfl

theorem manyNodeFrameDouble (τ : F →+* ℂ) (g : F ≃ₐ[K] F)
    (ok : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → Prop)
    (v : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → Values (F := F) Lab)
    (hok : ∀ r z a b, ok r z a b ↔ ok r (g • z) (fun j => g • a j) (fun j => g • b j))
    (hv : ∀ r z a b, ok r z a b → MarkedProjection.transport g (v r z a b) =
      v r (g • z) (fun j => g • a j) (fun j => g • b j))
    (Z : FrameForms Lab d) (E₀ : EllipticChart Lab) :
    let keep := manyNodeDoubleRows P₀ Q hQ basis β₀ β idx ok
    let val := manyNodeDoubleRows P₀ Q hQ basis β₀ β idx v
    let act := columnProduct (columnLinear N P₀ Q hQ fixed basis) (doublePure N β₀ β)
    let M := curveBoxMatrix idx act g
    let perm := (curveBoxTransport M.val M.isUnit).toEquiv
    let grid := fun x => Q484.FourierCut.gridPoint (torsionEquiv d N x)
    (∀ x, keep x → GridValues τ (val x) Z E₀ (fun j => (grid x j : ℂ))) →
    ∀ x, keep x → GridValues (τ.comp g.toRingEquiv.toRingHom) (val x) Z E₀
      (fun j => (grid (perm x) j : ℂ)) := by
  intro keep val act M perm grid hval x hx
  have hk : keep (perm x) := by
    unfold keep
    rw [show perm x = curveBoxTransport M.val M.isUnit x from rfl,
      manyNodeDoubleRows_act P₀ Q hQ fixed basis β₀ β idx ok g x]
    exact (hok _ _ _ _).mp hx
  have h : MarkedProjection.transport g (val x) = val (perm x) := by
    unfold val
    rw [show perm x = curveBoxTransport M.val M.isUnit x from rfl,
      manyNodeDoubleRows_act P₀ Q hQ fixed basis β₀ β idx v g x]
    exact hv _ _ _ _ hx
  have ht := hval (perm x) hk
  rw [← h] at ht
  exact ⟨ht.scalar, ht.second, ht.wp, ht.wp', ht.mark, ht.torus, ht.regular, ht.plus, ht.separated⟩
#print axioms manyNodeFrameDouble
end
end Q484.JointCrystal
