import Q484.HeightFull.AbscissaDivision
import Q484.HeightFull.AbscissaOrbit
import Q484.HeightFull.AbscissaPure

namespace Q484.HeightFull
open Q484.Local Q484.AddChange Q484.Height Q484.Height.MarkedProjection Q484.Crystal
open scoped Classical
variable {I : Type} [LinearOrder I] [Fintype I] {N d : ℕ} [NeZero N]
    (e : Fin d ≃ Col I (PairIndex I))
variable {B E U : Type} [AddCommGroup B] [AddCommGroup E] [AddCommGroup U]
  (Q : E) (basis : killedBy N E ≃+ TorsionCoords I N)
  (β : killedBy N U ≃+ ZMod N × ZMod N)
  (p : E →+ (I → B)) (t : U →+ B)
  {K : I → Type} [∀ i, Fintype (K i)]

theorem orbitMarkedAbscissas
    (H : B → ℝ) (nonneg : ∀ x, 0 ≤ H x)
    (scale : ∀ (n : ℕ) x, H (n • x) = (n : ℝ)^2 * H x)
    (parallelogram : ∀ x y, H (x+y) + H (x-y) = 2*H x + 2*H y)
    (R : I → B) (hR : p (N • Q) = R) (D : ∀ i, K i → B)
    {L : Type} [Field L] (X : B → L) (C : ℝ)
    (comparison : ∀ (F : Type) [Field F] [NumberField F] (f : F →+* L) (P : B) (x : F),
      f x = X P → affineHeight (fun _ : Unit => x) ≤ 2 * H P + C)
    (z : Fin d → ZMod N) {F : Type} [Field F] [NumberField F] (f : F →+* L)
    (a : Values (F:=F) K) (xp xm : ∀ i, K i → F) (x : Bool × Fin 2 → F)
    (hw : ∀ i, f (a.W i) = X (orbitShiftActual e Q basis β p t z (.inl i)))
    (hp : ∀ i k, f (xp i k) = X (orbitShiftActual e Q basis β p t z (.inl i) + D i k))
    (hm : ∀ i k, f (xm i k) = X (orbitShiftActual e Q basis β p t z (.inl i) - D i k))
    (hx : ∀ u, f (x u) = X (orbitShiftActual e Q basis β p t z (.inr u))) :
    jointEnvelope (markedAbscissas a xp xm)
      (((Fintype.card I : ℝ) + 2 * Fintype.card (Σ i, K i)) *
        (4 * (∑ i, H (R i)) + 4 * (∑ w : Σ i, K i, H (D w.1 w.2)) + C)) ∧
    jointEnvelope (fun y => ∃ u, x u = y) (4*C) := by
  have hN : 0 < N := NeZero.pos N
  constructor
  · refine markedAbscissasDivision H nonneg scale parallelogram R
      (fun i => orbitShiftActual e Q basis β p t z (.inl i)) D hN
      (ZMod.val_lt (z (e.symm .scalar))).le ?_ a xp xm C
      (fun i => comparison F f _ _ (hw i)) (fun i k => comparison F f _ _ (hp i k))
      (fun i k => comparison F f _ _ (hm i k))
    intro i
    rw [orbitShiftActual_marked_mul, hR]
  · exact abscissaPure H nonneg scale parallelogram
      (fun u => orbitShiftActual e Q basis β p t z (.inr u)) x hN
      (orbitShiftActual_pure_mul e Q basis β p t z) (fun u => comparison F f _ _ (hx u))

#print axioms orbitMarkedAbscissas
end Q484.HeightFull
