import Q484.JointCrystal.ManyPairMovingBad
import Q484.JointCrystal.ManyPairGrid
namespace Q484.JointCrystal
open Q484.Height Q484.Height.SigmaPeriods Q484.Height.MarkedProjection Q484.Quant
open Q484.HeightFull Q484.Mixed MvPolynomial
attribute [local instance] weierstrassAction
open scoped Classical
set_option maxHeartbeats 2200000
variable {S L F U X G : Type} [Fintype S] [DecidableEq S] [Field L] [CharZero L]
  [Field F] [Algebra L F] [DecidableEq F] {d N : ℕ}
  {E : Option S → WeierstrassCurve.Affine L}
local notation "Lab" => (fun _ : Option S × Fin 2 => Empty)
theorem pairOrbitReadN6
    (B : (G → ManyNodePoints E F N) → G → Option S × Fin 2 → F)
    (g : F ≃ₐ[L] F)
    (hb : ∀ Q y, manyPairValid Q y → ∀ i, g (B Q y i) =
      B (fun z a b => torsionTranslate N g (Q z a b)) y i)
    (W : Fin d → Unit × P Lab → MvPolynomial (Unit × P Lab) L)
    (q : U → MvPolynomial (Unit × P Lab) L)
    (y : X → X → G) (k : X → X → Fin d → ℕ) :
    let read := fun (Q : G → ManyNodePoints E F N) (u : U) => Matrix.of fun a b : X =>
      jetAtPoint (denom Lab) W q (point (manyPairValid Q (y a b))
        (manyPairValues Q (B Q) (y a b))) u (k a b)
    ∀ Q u, (read Q u).map g = read (fun z a b => torsionTranslate N g (Q z a b)) u := by
  intro read Q u
  ext a b
  let R : G → ManyNodePoints E F N := fun z i j => torsionTranslate N g (Q z i j)
  let z := y a b
  have hv : manyPairValid Q z ↔ manyPairValid R z := by
    have he (i) (p : ((E i).baseChange F).Point) : g • p ≠ 0 ↔ p ≠ 0 := by
      exact not_congr (map_eq_zero_iff (DistribMulAction.toAddEquiv ((E i).baseChange F).Point g)
        (DistribMulAction.toAddEquiv ((E i).baseChange F).Point g).injective)
    exact ⟨fun h i j => (he i _).mpr (h i j),fun h i j => (he i _).mp (h i j)⟩
  change g (jetAtPoint (denom Lab) W q (point (manyPairValid Q z)
    (manyPairValues Q (B Q) z)) u (k a b)) = jetAtPoint (denom Lab) W q
      (point (manyPairValid R z) (manyPairValues R (B R) z)) u (k a b)
  by_cases h : manyPairValid Q z
  · have ht : transport g (manyPairValues Q (B Q) z) = manyPairValues R (B R) z := by
      have hx (i) (p : ((E i).baseChange F).Point) :
          g (gridAffineX (E i) p) = gridAffineX (E i) (g • p) := by
        cases p with
        | zero => exact map_zero g
        | some x y h => rfl
      have hY (i) (p : ((E i).baseChange F).Point) :
          g (gridAffineY (E i) p) = gridAffineY (E i) (g • p) := by
        cases p with
        | zero => exact map_zero g
        | some x y h =>
          change g (2*y) = 2*g y
          rw [map_mul,map_ofNat]
      simp only [transport,manyPairValues,map_zero,hb Q z h,R,torsionTranslate,hx,hY]
      all_goals congr 1 <;> funext i j <;> exact Empty.elim j
    rw [jetAtPoint_on _ _ _ _ ((valid _ _).mpr h),jetAtPoint_on _ _ _ _ ((valid _ _).mpr (hv.mp h))]
    apply orbitBaseJet_map
    exact equivariant g _ _ hv (fun _ => congrArg Values.X ht)
      (fun i _ => congrArg (fun v => v.B i) ht) (fun i _ => congrArg (fun v => v.W i) ht)
      (fun i _ => congrArg (fun v => v.W' i) ht) (fun i j _ => congrArg (fun v => v.U i j) ht)
      (fun i j _ => congrArg (fun v => v.Y i j) ht)
  · rw [manyPairMovingZero Q _ _ _ z h, manyPairMovingZero R _ _ _ z (mt hv.mpr h),map_zero]
#print axioms pairOrbitReadN6
end Q484.JointCrystal
