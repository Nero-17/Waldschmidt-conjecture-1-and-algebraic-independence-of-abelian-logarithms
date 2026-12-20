import Q484.SingleCrystal.ChainApproxParallelogram
import Q484.SingleCrystal.ChainCanonicalHeight
import Q484.SingleCrystal.ChainSymHeight
import Q484.SingleCrystal.ChainOmegaPair
namespace Q484.HeightFull
open Q484.Height Q484.AddChange Q484.JointCrystal WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 1700000
theorem chainOmegaHeightAux {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω]
    [Algebra.IsAlgebraic K Ω] (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    (h : Ω → ℝ) (norm : ∀ (F : Type) [Field F] [NumberField F] (g : F →+* Ω) (x : F),
      h (g x) = affineHeight (fun _ : Unit => x))
    (add : ∃ B : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra K F] (x : Fin 3 → F),
      |Height.logHeight (fun i => (WeierstrassCurve.addSubMap (W.baseChange F) i).eval x) -
        2 * Height.logHeight x| ≤ B * Module.finrank ℚ F) :
    ∃ (H : Point (W.baseChange Ω) → ℝ) (D : ℝ),
      (∀ a b, H (a+b) + H (a-b) = 2 * H a + 2 * H b) ∧
      ∀ a, |h (markedX a) - 2 * H a| ≤ D := by
  obtain ⟨A,sym⟩ := chainSymHeight
  obtain ⟨B,prod⟩ := add
  let f := fun R : Point (W.baseChange Ω) => h (markedX R)
  suffices hb : ∀ P Q, |f (P+Q) + f (P-Q) - 2*(f P + f Q)| ≤ 3*A+B by
    obtain ⟨H,par,diff⟩ := chainCanonicalHeight f _ hb
    exact ⟨H,_,par,diff⟩
  intro P Q
  obtain ⟨F,field,num,alg,g,X,Y,rfl,rfl⟩ := chainOmegaPair W P Q
  have hx (T : Point (W.baseChange F)) :
      f (Point.map (W':=W) g T) = affineHeight (fun _ : Unit => markedX T) := by
    rw [← norm F g.toRingHom]
    apply congrArg h
    cases T with
    | zero => exact (map_zero g.toRingHom).symm
    | some => rfl
  rw [← map_add,← map_sub,hx,hx,hx,hx]
  letI : (W.baseChange F).IsElliptic := by
    change (W.map (algebraMap K F)).IsElliptic
    infer_instance
  exact chainApproxParallelogram (W:=W.baseChange F) A B (sym F _) (prod F) X Y
#print axioms chainOmegaHeightAux
end Q484.HeightFull
