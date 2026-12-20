import Q484.JointCrystal.ManyPairMovingBad
import Q484.JointCrystal.ManyPairGrid
import Q484.JointCrystal.ManyPairPoints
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
open Q484.Arch Q484.Smooth Q484.Crystal Q484.Upper Q484.General Q484.Stopping
private theorem pairOrbitFixedN6
    (Q : G → ManyNodePoints E F N) (B : G → Option S × Fin 2 → F)
    (g : F ≃ₐ[L] F) (π : Equiv.Perm G)
    (hp : ∀ y i j, Q (π y) i j = torsionTranslate N g (Q y i j))
    (hb : ∀ y, manyPairValid Q y → ∀ i, g (B y i) = B (π y) i)
    (W : Fin d → Unit × P Lab → MvPolynomial (Unit × P Lab) L)
    (q : U → MvPolynomial (Unit × P Lab) L) (u : U) (z : G) (k : Fin d → ℕ) :
    g (jetAtPoint (denom Lab) W q (point (manyPairValid Q z)
      (manyPairValues Q B z)) u k) = jetAtPoint (denom Lab) W q
        (point (manyPairValid Q (π z)) (manyPairValues Q B (π z))) u k := by
  have hv : manyPairValid Q z ↔ manyPairValid Q (π z) := by
    have he (i) (p : ((E i).baseChange F).Point) : g • p ≠ 0 ↔ p ≠ 0 := by
      exact not_congr (map_eq_zero_iff (DistribMulAction.toAddEquiv ((E i).baseChange F).Point g)
        (DistribMulAction.toAddEquiv ((E i).baseChange F).Point g).injective)
    unfold manyPairValid
    simp only [hp]
    exact ⟨fun h i j => (he i _).mpr (h i j),fun h i j => (he i _).mp (h i j)⟩
  change g (jetAtPoint (denom Lab) W q (point (manyPairValid Q z)
    (manyPairValues Q B z)) u k) = jetAtPoint (denom Lab) W q
      (point (manyPairValid Q (π z)) (manyPairValues Q B (π z))) u k
  by_cases h : manyPairValid Q z
  · have ht : transport g (manyPairValues Q B z) = manyPairValues Q B (π z) := by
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
      simp only [transport,manyPairValues,map_zero,hb z h,hp,torsionTranslate,hx,hY]
      all_goals congr 1 <;> funext i j <;> exact Empty.elim j
    rw [jetAtPoint_on _ _ _ _ ((valid _ _).mpr h),jetAtPoint_on _ _ _ _ ((valid _ _).mpr (hv.mp h))]
    apply orbitBaseJet_map
    exact equivariant g _ _ hv (fun _ => congrArg Values.X ht)
      (fun i _ => congrArg (fun v => v.B i) ht) (fun i _ => congrArg (fun v => v.W i) ht)
      (fun i _ => congrArg (fun v => v.W' i) ht) (fun i j _ => congrArg (fun v => v.U i j) ht)
      (fun i j _ => congrArg (fun v => v.Y i j) ht)
  · rw [manyPairMovingZero Q _ _ _ z h, manyPairMovingZero Q _ _ _ (π z) (mt hv.mpr h),map_zero]
private theorem pairProductMapN6 [DecidableEq G] (g : F ≃ₐ[L] F) (π : Equiv.Perm G)
    (J : ℕ) (f : G → (Fin d → ℕ) → F) (hf : ∀ z k, g (f z k) = f (π z) k) :
    (productJet J f).map g = (productJet J f).submatrix (productPerm d J π) (productPerm d J π) := by
  ext a b
  simp only [Matrix.map_apply, Matrix.submatrix_apply, productPerm,
    Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, productJet, shiftedJet, Matrix.of_apply,
    globalJetOrder, Equiv.coe_fn_mk, Equiv.Perm.one_apply, Equiv.apply_eq_iff_eq]
  change g (if a.2 = b.2 ∧ b.1.val ≤ a.1.val then f b.2 (a.1.val - b.1.val) else 0) = _
  by_cases h : a.2 = b.2 ∧ b.1.val ≤ a.1.val
  · simp only [if_pos h]; exact hf _ _
  · simp only [if_neg h, map_zero]

theorem pairOrbitTransportN6 [NeZero N]
    (h : Fin d ≃ Q484.CrystalFull.Letter S)
    (ρ : (F ≃ₐ[L] F) →* CoordinateAut (Q484.CrystalFull.Letter S) N)
    (Q : (Fin d → ZMod N) → ManyNodePoints E F N)
    (B : (Fin d → ZMod N) → Option S × Fin 2 → F)
    (g : F ≃ₐ[L] F)
    (W : Fin d → Unit × P Lab → MvPolynomial (Unit × P Lab) L)
    (q : U → MvPolynomial (Unit × P Lab) L) (u : U) (J : ℕ) :
    let π := (curveBoxTransport (manyNodeBoxMatrix N h (ρ g)).val
      (manyNodeBoxMatrix N h (ρ g)).isUnit).toEquiv
    let Z := productJet J (fun z => jetAtPoint (denom Lab) W q
      (point (manyPairValid Q z) (manyPairValues Q B z)) u)
    (∀ y i j, Q (π y) i j = torsionTranslate N g (Q y i j)) →
    (∀ y, manyPairValid Q y → ∀ i, g (B y i) = B (π y) i) →
    Z.map g = Z.submatrix (productPerm d J π) (productPerm d J π) := by
  intro π Z hp hb
  exact pairProductMapN6 g π J _ (pairOrbitFixedN6 Q B g π hp hb W q u)
#print axioms pairOrbitTransportN6
end Q484.JointCrystal


