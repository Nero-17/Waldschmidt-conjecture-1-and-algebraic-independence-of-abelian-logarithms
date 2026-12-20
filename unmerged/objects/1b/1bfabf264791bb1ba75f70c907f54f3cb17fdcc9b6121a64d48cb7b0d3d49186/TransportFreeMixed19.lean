import Q484.CrystalFull.TransportFreeDual
import Q484.CrystalFull.TransportFreeEvalRepr
import Q484.CrystalFull.TransportFreeRepr
import Q484.CrystalFull.TransportFreeShift
import Q484.CrystalFull.TransportFreeSpan
namespace Q484.CrystalFull
open Q484.Crystal DividedPowerAlgebra Polynomial KaehlerDifferential
universe u
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency true
noncomputable section
variable {R U B : Type u} [CommRing R] [CommRing U] [CommRing B]
  [Algebra R U] [Algebra R B] {I : Ideal U} {d : DividedPowers I}
  {N : ℕ} {L : Type u} {E : PrimitiveSystem R B U L}
  {pos : 0 < N} {hs : (N : U) = 0}
variable [Algebra R (DividedPowerAlgebra U U)] [IsScalarTower R U (DividedPowerAlgebra U U)]

private theorem compatFree (R U S : Type u) [CommRing R] [CommRing U] [CommRing S]
    [Algebra R U] [Algebra U S] [Algebra R S] [IsScalarTower R U S] :
    LinearMap.CompatibleSMul S S R U := inferInstance

local instance [IsScalarTower R U (DividedPowerAlgebra U U)] : LinearMap.CompatibleSMul (DividedPowerAlgebra U U) (DividedPowerAlgebra U U) R U :=
  compatFree R U (DividedPowerAlgebra U U)

theorem freeMixedData (H : TraceChartSystem E I d pos hs) (k i j : L)
    (c : B) (ω : Ω[B⁄R])
    (δ : Derivation U (DividedPowerAlgebra U U) (DividedPowerAlgebra U U))
    (hd : ∀ n : ℕ, δ (dp U (n+1) (1 : U)) = dp U n (1 : U))
    (edgeD : (B →ₐ[R] (DividedPowerAlgebra U U)) → (B →ₐ[R] (DividedPowerAlgebra U U)) → (DividedPowerAlgebra U U))
    (edge : (B →ₐ[R] U) → (B →ₐ[R] U) → U)
    (nat : ∀ x hx a b, freeEval d x hx (edgeD a b) =
      edge (((freeEval d x hx).restrictScalars R).comp a)
        (((freeEval d x hx).restrictScalars R).comp b))
    (diag : edge (E.f i) (E.f i) = E.f i c)
    (closed : δ (edgeD ((IsScalarTower.toAlgHom R U (DividedPowerAlgebra U U)).comp (E.f i))
      (((freePath pos hs).restrictScalars R).comp (H.atlas.path k))) +
      (transportMixedPullExists (δ.restrictScalars R)
        (((freePath pos hs).restrictScalars R).comp (H.atlas.path k))).choose ω = 0) :
    Nonempty (MixedPathData H k i j c ω (edge (E.f i) (E.f j))) := by
  obtain ⟨e,he⟩ := transportFreeRepr (transportFreeSpan U)
    (evalCoef δ (freeEval d 0 I.zero_mem)) (freeDual_dp d δ hd)
  have hroot : δ (freePath pos hs (AdjoinRoot.root _)) = 1 := by
    rw [freePath_root,hd 0,dp_zero]
  exact ⟨{ D := DividedPowerAlgebra U U
           repr := e.toLinearMap
           φ := freePath pos hs
           ev := freeEval d
           hev := freeEval_path d pos hs
           eval_repr := freeEval_repr d e he
           edgeD := edgeD
           edge := edge
           nat := nat
           diag := diag
           δ := δ
           hroot := hroot
           hshift := transportFreeShift δ hd e he
           closed := closed
           right := rfl }⟩
#print axioms freeMixedData
end
end Q484.CrystalFull



