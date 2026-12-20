import Q484.JointCrystal.ManyPairGridSafe
import Q484.JointCrystal.ManyPairSharedLocal
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height Q484.General Q484.Scales Q484.FourierCut
open WeierstrassCurve.Affine Finset Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ} (h : Fin d ≃ Letter ι)
    (N : ℕ) [NeZero N]

theorem manyPairValidChart {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [DecidableEq Ω] [Algebra Ω ℂ]
    {E : Option ι → WeierstrassCurve.Affine K} (betti : ∀ i, CurveBetti (E i) Ω)
    (M : IntermediateField K Ω) [DecidableEq M] (P : (Fin d → ZMod N) → ManyNodePoints E M N)
    (hp : ∀ y i j, Point.map (W' := E i) (IsScalarTower.toAlgHom K M Ω) (P y i j).val =
      (manyNodeDecode betti N (y ∘ h.symm) i j).val) :

    ∀ y, manyPairValid P y ↔ y ∉ manyPairChartSet h N := by
  intro y
  refine ⟨?_,manyPairChartKeep h N betti M P hp y⟩
  intro valid bad
  obtain ⟨⟨i,j⟩,_,hh⟩ := mem_biUnion.mp bad
  have z := (mem_filter.mp hh).2
  apply valid i j
  apply Point.map_injective (W' := E i) (IsScalarTower.toAlgHom K M Ω)
  rw [hp,map_zero]
  let e := (betti i).basis N (NeZero.ne N)
  change (e.symm (y (h.symm (i,0,j)), y (h.symm (i,1,j)))).val = 0
  have pair : (y (h.symm (i,0,j)), y (h.symm (i,1,j))) = (0 : ZMod N × ZMod N) :=
    Prod.ext (congrFun z 0) (congrFun z 1)
  rw [pair,map_zero]
  rfl

open Q484.Height.MarkedProjection Q484.HeightFull MvPolynomial
theorem manyPairLocalMask {F L V K : Type} [Field F] [Field L] [Algebra L F] [NormedField K]
    {S : Type} [Fintype S] [DecidableEq S] {good realGood : Prop} (halign : good ↔ realGood)
    (a a₀ : Values (F:=F) (fun _ : Option S × Fin 2 => Empty))
    (σ : F →+* K) (z : V → K)
    {U : Type}
    (W : Fin d → Unit × P (fun _ : Option S × Fin 2 => Empty) →
      MvPolynomial (Unit × P (fun _ : Option S × Fin 2 => Empty)) L)
    (W₀ : Fin d → Unit × P (fun _ : Option S × Fin 2 => Empty) →
      MvPolynomial (Unit × P (fun _ : Option S × Fin 2 => Empty)) (MvPolynomial V F))
    (q q₀ : U → MvPolynomial (Unit × P (fun _ : Option S × Fin 2 => Empty)) L)
    (u : U) (k : Fin d → ℕ) (m P₀ : ℝ) :
    let den := denom (fun _ : Option S × Fin 2 => Empty)
    let raw := σ (Q484.HeightFull.jetAtPoint den W q (point good a) u k)
    let poly := eval z (MvPolynomial.map σ (manyPairSymbolicJet den W₀ q₀ (point realGood a₀) u k))
    (good → realGood → Q484.Tensor.localPair ((2:ℝ)^m) ((2:ℝ)^(-40*P₀)) raw poly) →
    Q484.Tensor.localPair ((2:ℝ)^m) ((2:ℝ)^(-40*P₀)) raw poly := by
  intro den raw poly onGood
  by_cases hv : good
  · exact onGood hv (halign.mp hv)
  have hz := mt halign.mpr hv
  have h₁ : ¬ ∀ t, point good a t (den t) ≠ 0 := fun hh => hh () (by simp [point,den,denom,hv])
  have h₂ : ¬ ∀ t, point realGood a₀ t (den t) ≠ 0 := fun hh => hh () (by simp [point,den,denom,hz])
  simp only [raw, poly, Q484.HeightFull.jetAtPoint, manyPairSymbolicJet, if_neg h₁, if_neg h₂, map_zero,
    Q484.Tensor.localPair, sub_zero, norm_zero]
  exact ⟨by positivity,by positivity,by positivity⟩

#print axioms manyPairValidChart
#print axioms manyPairLocalMask
end
end Q484.JointCrystal
