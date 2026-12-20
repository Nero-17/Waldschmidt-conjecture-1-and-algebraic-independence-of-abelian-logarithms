import Q484.SignedFull.SingleTowerPower83
import Q484.SignedFull.SingleTowerModelGround83
import Q484.SignedFull.SingleExactChart22
import Q484.HeightFull.Rank61JointRoot
import Q484.HeightFull.ChosenJointChar
import Q484.Readout.ShiftStandard
namespace Q484.CompareFull.Split
open Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open Q484.Arch Q484.Mixed Q484.ChartPhysical Q484.FourierCut Q484.Height Q484.Crystal MvPolynomial Matrix
open Q484.Height.MarkedProjection Q484.Main Filter
open scoped Classical
set_option maxHeartbeats 1700000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency true
variable {I : Type} [LinearOrder I] [Fintype I] [Fintype (PairIndex I)]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    {H : I ⊕ (Fin 2 ⊕ Fin 2) → Type} [∀ i, Fintype (H i)] [∀ i, IsEmpty (H i)]
    {r d d₀ : ℕ}
local notation "J" => PairIndex I
set_option synthInstance.maxSize 8192
noncomputable section
open Q484.Signed.Direct Q484.HeightDisk
local instance diagFramesGroundEq83 : DecidableEq (PairIndex I) := inferInstance
open Q484.HeightFull Q484.JointCrystal
theorem rank83SingleTowerFramesGround {marks : I → Type} [∀ i,Fintype (marks i)] [Fintype (MarkParam I J)] [Nonempty (MarkParam I J)]
    {E : ℝ} {target : Option ℝ} {K Cside C : ℝ}
    (e : Fin d ≃ SingleCol I J) (idx : Fin d₀ ≃ Col I J) (row col : J → I)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
    (u v : ℕ) {S : Type} [Fintype S] (U : S → Matrix (Fin 2) (Fin 2) ℂ)
    (Ω : S → (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (hτ : ∀ s, (U s).det ≠ 0)
    (hU : ∀ s, ∀ w : ℂ × ℂ, U s *ᵥ periodPair w = periodPair ((U s).det • (Ω s).symm w))
    (hdet : ∀ s, (U s).det = 2 * Real.pi * Complex.I)
    (periods : S → FW.Periods) (ha : ∀ s, (Ω s (1,0)).1 = (periods s).a)
    (hb : ∀ s, (Ω s (0,1)).1 = (periods s).b)
    (curve : S → EllipticChart H) (simple : ∀ s z, (curve s).S z = 0 → deriv (curve s).S z ≠ 0)
    (zeros : ∀ s z, (curve s).S z = 0 → ∃ j, z = FW.period (periods s) j)
    (n : ℕ) (hn : 0 < n) (hd : 0 < d) (hr : 0 < r) (hu : 41 ≤ u) (hv : 154 ≤ v)
    (side : ((u+v+50:ℕ):ℝ) ≤ Cside) (cost : ((u+v+50:ℕ):ℝ) ≤ C)
    (E₀ : WeierstrassCurve ℚ) (W T : PowerSeries ℚ)
    (hw : LongWEquation E₀ W) (hflow : PowerSeries.derivative (PowerSeries.X*T) =
      PowerSeries.subst (PowerSeries.X*T) (longField E₀ W))
    {A₀ : PsiAxis I → Type} [Fintype (Unit × P A₀)] (axis : Sigma A₀ ≃ J)
    {Ground : Type} [Field Ground] [NumberField Ground] (z₀ : I → Ground) (b₀ a₀ : ℕ) (h₁ : b₀+8 ≤ a₀) (h₂ : a₀+4 ≤ u)
    {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ)
    {α Ccut : ℝ} (hα : 0 ≤ α) (hα' : α ≤ exponent d (2*r)) (hc₀ : 1 ≤ Ccut)
    (loss : target.elim 2 (fun t => max (E+3) t + 4) ≤ (u:ℝ)) :
    ∃ power : ℕ, ∀ᶠ i in atTop, let m := seq i
    let D := (Δ i:ℝ)
    ∀ [NeZero (m^(2*r))] [Nonempty (Fin ⌈(Q484.Scales.X m)^3⌉₊)],
    let N := m^(2*r)
    let R := smoothR m
    let Y := Multiplicative (Fin d → ZMod N)
    (2:ℝ)^30 * (2*d+2:ℕ) ≤ K →
    ∀ {F B B₀ G₀ : Type} [Field F] [NumberField F] [Algebra Ground F] [AddCommGroup B] [AddCommGroup B₀] [AddCommGroup G₀]
      (σ₀ : F →ₐ[ℚ] ℂ) (root : ZMod N ≃+ killedBy N (Additive Fˣ))
      (β : killedBy N B ≃+ ZMod N × ZMod N) (coord : B → Fin 3 → F)
      (β₀ : killedBy N B₀ ≃+ ZMod N × ZMod N)
      (R₀ Q : G₀) (hQ : N • Q = R₀) (basis : killedBy N G₀ ≃+ TorsionCoords I N)
      (base : G₀ →+ (I → B₀)) (mark : ∀ i, marks i → B₀)
      (coords : ∀ z, (basis z).1 = coordinateKilledBy N I β₀ (torsionProjection N base z)),
    let mult : N • (n • Q) = n • R₀ := (smul_comm N n Q).trans (congrArg (n • ·) hQ)
    let ok := singleNodeRows e (n • R₀) (n • Q) mult basis β₀ (manyNodeDoubleGood base mark)
    let proj := fun i => (Pi.evalAddMonoidHom (fun _ : I => B₀) i).comp base
    ∃ (ζ : F) (χ : Y → Y →* Fˣ) (changeRoot : (F →ₐ[ℚ] ℂ) → (ZMod N ≃+ ZMod N))
      (chart arch : Finset Y),
      σ₀ ζ = ZMod.stdAddChar (1:ZMod N) ∧ ζ^N = 1 ∧ Function.Injective χ ∧
      (∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val) ∧
      ((root ((changeRoot σ₀).symm 1)).val.toMul : F) = ζ ∧
      (∀ t, ((root t).val.toMul : F)^N = 1) ∧
      (∀ (σ : F →ₐ[ℚ] ℂ) t, σ ((root t).val.toMul : F) =
        Complex.exp ((↑(changeRoot σ t).val : ℂ) * (2 * Real.pi * Complex.I / (N:ℂ)))) ∧
      (∀ y, y ∈ chart ↔ ¬ok y.toAdd) ∧
      chart.card * (2 * ⌊R⌋₊^40) ≤ Fintype.card Y ∧ (∀ y ∉ chart, ok y.toAdd) ∧
      chart ⊆ arch ∧ (arch \ chart).card * N^2 ≤ (Fintype.card I + 2) * Fintype.card Y ∧
      arch.card * ⌊R⌋₊^40 ≤ Fintype.card Y ∧
      (∀ (β' : killedBy N B ≃+ ZMod N × ZMod N) (δ : ZMod N ≃+ ZMod N),
        ∀ y ∉ arch, ∀ i, chosenGeneratorBase β'
          (chosenBasisChange β β' δ ((y.toAdd ∘ e.symm) ∘ collapseCol)) i ≠ 0) ∧
      (∀ {K C : Type} [AddCommGroup C]
        [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K]
        (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
        (hpN : ¬ p ∣ N) (P : B₀ →+ C) (inj : Function.Injective P)
        (D : AddSubgroup C) (param : parameterDisk p K ≃+ D)
        (size : Nat.card {a : C // N • a = 0} = N^2)
        (small : ∀ i, base R₀ i ∈ D.comap P),
      ∃ except : Finset Y, chart ⊆ except ∧
        except.card * ⌊smoothR m⌋₊^40 ≤ Fintype.card Y ∧
        ∀ y ∉ except, ∀ i, rankArchTorusRow (proj i) (D.comap P)
          (orbitMarkedPoint (n • Q) basis ((y.toAdd ∘ e.symm) ∘ collapseCol)) ≠ 0) ∧
    ∀ (L : ℕ) (_ : 1 ≤ L) (_ : L ≤ m^5) (x : MarkParam I J → Fin L)
      (σ : F →ₐ[ℚ] ℂ) (s : S) {A : Type} [AddCommGroup A] (β' : killedBy N B ≃+ ZMod N × ZMod N)
      (cop : n.Coprime N) (expE : (ℂ × ℂ) →+ A) (ι : B →+ A)
      (period : ∀ w : ℤ × ℤ, ι (β'.symm ((w.1 : ZMod N),(w.2 : ZMod N))).val =
        expE (Ω s ((w.1:ℂ)/N,(w.2:ℂ)/N)))
      (hg : σ (algebraMap ℚ F (E₀.c₄/12)) = (curve s).g₂)
      (hc : ∀ b z t, b ≠ 0 → expE (z,t) = ι b →
        (curve s).S z ≠ 0 ∧ ∀ j : Fin 3, σ (coord b j) = ![t - (curve s).ζ z, (curve s).X z, (curve s).Y z] j),
    let g₂ := algebraMap ℚ F (E₀.c₄/12)
    let node := fun i => gridNode F (x i)
    let diagMap := e.symm ∘ collapseCol ∘ idx
    let point := fun t : Y => chosenGeneratorPoint idx β coord (fun b => ((root b).val.toMul : F))
      (Multiplicative.ofAdd (t.toAdd ∘ diagMap))
    let act := rank61SingleAct (I:=I) β β' (changeRoot σ) n cop
    let hn₀ : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    let M := (2 * Real.pi * Complex.I : ℂ) •
      ((singleMatrix (markedIncrementMatrix row col (fullPoint a (some x)) (n:ℂ) hn₀ (Ω s) (U s) (hτ s))).submatrix e e)ᵀ
    let h₀ := fun j : Fin (2*r) → Fin d => eval node (coefficients row col r f a F (selectCol ∘ e ∘ j))
    ∀ (letter : ((Fin (2*r) × Fin ⌈(Q484.Scales.X m)^3⌉₊) × BoundedFrequency d m) →
        MvPolynomial (Unit × P A₀) F) (D₀ bits : ℕ) (G : ℝ),
      (∀ t, (letter t).totalDegree ≤ D₀) →
      (∀ (ψ : F →+* ℂ) t j, ‖ψ ((letter t).coeff j)‖ ≤ Real.exp G) →
      (D₀:ℝ) ≤ (m:ℝ)*R^(b₀+7) → G + (bits:ℝ)*Real.log 2 ≤ (m:ℝ)*R^(b₀+7) →
    let ξ := scalarSeries (longX W⁻¹ T E₀.b₂)
    let cut := ⌈Ccut*precision α m (Δ i)⌉₊
    let series := fun b w => psiChartSeries g₂ n row col
      (PowerSeries.map (algebraMap ℚ F) ξ) axis (letter (b,w))
    let q := fun b w => chosenPsiCut (chosenTotalTerms (series b w)) (chosenTotalCoeff (series b w))
      chosenTotalIndex (fun j => algebraMap Ground F (z₀ j)) cut
    let left := fun b w => productJet (jetOrder m) (fun y : Y =>
      rank61SingleSymbolic idx e row col (chosenGeneratorField (n:F) g₂) (point y) (q b w))
    LocalModel D E target power K Cside C (orbitGridUnit e act)
      (globalFullTransform (fun _ : Fin (2*r) => M) (fun j => σ (h₀ j))) σ.toRingHom divisionQ (fun _ => χ) h₀ ζ
      (fun b w => (left b w).map (eval node)) := by
  have frames := fun s : S => rank83SingleTowerModelGround (E:=E) (target:=target) (K:=K)
    e idx row col f a u v (U s) (Ω s) (hτ s) (hU s) (hdet s) (periods s) (ha s) (hb s)
    (curve s) (simple s) (zeros s) n hn hd hr hu hv side cost
    E₀ W T hw hflow axis z₀ b₀ a₀ h₁ h₂ scale hα hα' hc₀ loss
  choose p hp using frames
  refine ⟨Finset.univ.sup p,?_⟩
  filter_upwards [Filter.eventually_all.mpr hp,scale.m_top.eventually (rankArchSingleExactChart («J»:=marks) e),
    scale.m_top.eventually (eventually_ge_atTop 1)] with i run sample hm
  intro m D nz ne N R Y hK F B B₀ G₀ _ _ _ _ _ _ σ₀ root β coord β₀ R₀ Q hQ basis base mark coords mult ok proj
  obtain ⟨ζ,χ,hζ,hroot,hχ,hval⟩ := chosenJointChar d σ₀ root
  obtain ⟨changeRoot,hrr⟩ := rank61JointRootExp root
  obtain ⟨chart,hchart,hb₀,valid,archs,recv⟩ := sample (2*r) (by omega) n R₀ Q hQ basis β₀ base mark coords
  obtain ⟨arch,sub,count,fee,good₀⟩ := archs (Equiv.refl Y)
  have good (β' : killedBy N B ≃+ ZMod N × ZMod N) (δ : ZMod N ≃+ ZMod N)
      (y : Y) (hy : y ∉ arch) (j : I ⊕ (Fin 2 ⊕ Fin 2)) :
      chosenGeneratorBase β' (chosenBasisChange β β' δ ((y.toAdd ∘ e.symm) ∘ collapseCol)) j ≠ 0 := by
    have h := good₀ β₀ δ y hy j
    rw [chosenBasisChange_base] at h ⊢
    have transfer (v : ZMod N × ZMod N) (hz : (β.symm v).val = 0) : (β₀.symm v).val = 0 := by
      have zero : v = 0 := by
        apply β.symm.injective
        rw [map_zero]
        exact Subtype.ext hz
      rw [zero,map_zero]
      rfl
    intro hz
    apply h
    rcases j with j|j|j <;> exact transfer _ hz
  refine ⟨ζ,χ,changeRoot,chart,arch,hζ,hroot,hχ,hval,?_,?_,hrr,hchart,hb₀,valid,sub,count,fee,good,recv,?_⟩
  · apply σ₀.injective
    change σ₀ ((root ((changeRoot σ₀).symm 1)).val.toMul : F) = σ₀ ζ
    rw [hrr,AddEquiv.apply_symm_apply,hζ,← shiftStandard,Complex.exp_nat_mul]
  · intro t
    exact congrArg (fun u : Fˣ => (u : F)) (show (root t).val.toMul ^ N = 1 from (root t).property)
  intro L hl hL x σ s A _ β' cop expE ι period hg hc g₂ node diagMap point act hn₀ M h₀ letter D₀ bits G
    hdeg hcoeff hD hG ξ cut series q left
  refine LocalModel.raisePower (power:=p s) ?_ hm (Finset.le_sup (f:=p) (Finset.mem_univ s))
  refine run s hK L hl hL x σ σ₀.toRingHom ζ χ hζ hroot hχ hval β β' coord root (changeRoot σ)
    cop expE ι period hg hc arch fee ?_ letter D₀ bits G hdeg hcoeff hD hG
  intro t ht w w'
  refine ⟨good β' (changeRoot σ) t ht,?_⟩
  intro j
  unfold w'
  rw [chosenBasisChange_split]
  exact hrr σ _
#print axioms rank83SingleTowerFramesGround
end
end Q484.CompareFull.Split

