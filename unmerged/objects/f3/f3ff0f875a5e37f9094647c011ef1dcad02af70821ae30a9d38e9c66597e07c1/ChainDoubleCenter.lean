import Q484.HeightFull.GridNaturalCenter
import Q484.HeightFull.GridPeriodCenter
import Q484.HeightFull.GridSigmaValue
import Q484.JointCrystal.ManyNodeSplitMap
import Q484.JointCrystal.CurveBoxChartDecode
namespace Q484.JointCrystal
open Q484.Crystal Q484.Height Q484.Height.PointBiextension Q484.Height.ComplexFactor
open Q484.Height.MarkedProjection Q484.FourierCut Q484.Mixed Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
variable {A C L U I : Type} [AddCommGroup A] [AddCommGroup C] [Field L] [Algebra L ℂ]
    [AddCommGroup U] [LinearOrder I] {N d : ℕ} [NeZero N]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    {D : PointBiextension A L} {ι : A →+ C} {u : ℂ →+ C} {Λ η : ℤ × ℤ →+ ℂ}
    (f : Col I (PairIndex I) ≃ Fin d) (Ω₀ Ω : Matrix (Fin 2) (Fin 2) ℂ)
    (B : I → Fin 2 → ℂ) (γ : PairIndex I → ℂ)
set_option quotPrecheck false
local notation "Z" => (periodForms ((modeColumns I).trans f)
    (manyNodeSplitPeriods f Ω₀ Ω B γ) (columnFlip ∘ f.symm))

theorem chainDoubleCenterRow (i : I) (j : upperMarks i) (x : Fin d → ℂ) :
    (Z).γ (.inl i) j x = (periodForms ((modeColumns I).trans f)
      (fullPeriods f Ω B γ) (columnFlip ∘ f.symm)).γ (.inl i) j x := by
  let a : PairIndex I := ⟨(i,j.val),j.property⟩
  let w := flipLabel (columnFlip ∘ f.symm) x
  change (manyNodeSplitPeriods f Ω₀ Ω B γ *ᵥ w) (f (.center a)) =
    (fullPeriods f Ω B γ *ᵥ w) (f (.center a))
  simp only [Matrix.mulVec,dotProduct,manyNodeSplitPeriods,Matrix.of_apply,Equiv.symm_apply_apply]

theorem chainDoubleCenter (V : D.Coordinates ι u Λ η)
    (q : U) (basis : killedBy N U ≃+ TorsionCoords I N)
    (i : I) (j : upperMarks i) (b : A) (z t w r : ℂ) (lift : U →+ D.H b)
    (hb : ι b = u r) (hq : ι (D.π b (lift q)) = u (z / N))
    (period : ∀ (x : TorsionCoords I N) (v : ℤ × ℤ),
      ((v.1 : ZMod N),(v.2 : ZMod N)) = x.1 i →
        ι (D.π b (lift (basis.symm x).val)) = u (Λ v / N))
    (center : ∀ (x : TorsionCoords I N) (v : ℤ × ℤ),
      ((v.1 : ZMod N),(v.2 : ZMod N)) = x.1 i →
      V.value b (lift (basis.symm x).val) (Λ v / N) r =
        Complex.exp (-(η v * w) + ((x.2 ⟨(i,j.val),j.property⟩).val : ℂ) *
          (2 * Real.pi * Complex.I / N)))
    (hw : r = N • w)
    (init : V.value b (lift q) (z / N) r =
      Complex.exp (centerExtend γ (.inl i) j / N - t / N * r))
    (y : Fin d → ZMod N) :
    let m := (columnSplit I N (y ∘ f)).1.1.val
    let a := gridPeriodLift f y (.inl i)
    let p := fun l => (Q484.FourierCut.gridPoint (residuePoint y) l : ℂ)
    (N:ℂ) * (Z).z (.inl i) p = m * z + Λ a →
    (N:ℂ) * (Z).t (.inl i) p = m * t + η a →
    V.value b (lift (orbitMarkedPoint q basis (y ∘ f))) ((Z).z (.inl i) p) r =
      Complex.exp ((Z).γ (.inl i) j p - (Z).t (.inl i) p * r) := by
  intro m a p ez et
  have nz : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hz : (Z).z (.inl i) p = (m * z + Λ a) / N := by
    rw [← ez,mul_div_cancel_left₀ _ nz]
  have ht : (Z).t (.inl i) p = m * (t/N) + η a / N := by
    rw [← mul_div_assoc,← add_div,← et,mul_div_cancel_left₀ _ nz]
  have hg := (chainDoubleCenterRow f Ω₀ Ω B γ i j p).trans
    (gridPeriodCenter f Ω B γ y (.inl i) j)
  refine gridOrbitExponential hw ht hg init ?_
  rw [hz,gridNaturalCenter V q basis f i j b z w r lift hb hq period center y]
  let l : PairIndex I := ⟨(i,j.val),j.property⟩
  let t₀ := (columnSplit I N (y ∘ f)).1.2.2 l
  have ch : Complex.exp ((t₀.val : ℂ) * (2 * Real.pi * Complex.I / N)) = ZMod.stdAddChar t₀ := by
    rw [show (t₀.val : ℂ) * (2 * Real.pi * Complex.I / N) =
      2 * Real.pi * Complex.I * (t₀.val : ℂ) / N by ring,
      ZMod.stdAddChar_apply,ZMod.toCircle_apply]
  rw [Complex.exp_add,Complex.exp_add]
  exact congrArg (fun x => V.value b (lift q) (z / N) r ^ m * (Complex.exp (-(η a * w)) * x))
    (ch.trans (gridPeriodCenterExp f y l).symm)
#print axioms chainDoubleCenter
end
end Q484.JointCrystal
