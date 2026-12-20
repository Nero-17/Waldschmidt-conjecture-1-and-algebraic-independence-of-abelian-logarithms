import Q484.HeightComplex.PointManyGrid
import Q484.JointCrystal.ManyNodeFrameDouble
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

theorem manyNodeFrameDoubleMany (τ : F →+* ℂ) (g : F ≃ₐ[K] F)
    (ok : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → Prop)
    (v : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → Values (F := F) Lab)
    (hok : ∀ r z a b, ok r z a b ↔ ok r (g • z) (fun j => g • a j) (fun j => g • b j))
    (hv : ∀ r z a b, ok r z a b → MarkedProjection.transport g (v r z a b) =
      v r (g • z) (fun j => g • a j) (fun j => g • b j))
    (Z : FrameForms Lab d) (E₀ : I ⊕ (Bool × Fin 2) → EllipticChart Lab) :
    let keep := manyNodeDoubleRows P₀ Q hQ basis β₀ β idx ok
    let val := manyNodeDoubleRows P₀ Q hQ basis β₀ β idx v
    let act := columnProduct (columnLinear N P₀ Q hQ fixed basis) (doublePure N β₀ β)
    let M := curveBoxMatrix idx act g
    let perm := (curveBoxTransport M.val M.isUnit).toEquiv
    let grid := fun x => Q484.FourierCut.gridPoint (torsionEquiv d N x)
    (∀ x, keep x → GridManyValues τ (val x) Z E₀ (fun j => (grid x j : ℂ))) →
    ∀ x, keep x → GridManyValues (τ.comp g.toRingEquiv.toRingHom) (val x) Z E₀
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
#print axioms manyNodeFrameDoubleMany
end
end Q484.JointCrystal
