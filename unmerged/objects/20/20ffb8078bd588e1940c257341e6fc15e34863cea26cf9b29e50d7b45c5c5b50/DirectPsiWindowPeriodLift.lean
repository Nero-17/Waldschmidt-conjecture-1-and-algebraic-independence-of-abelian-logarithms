import Q484.SignedFull.DirectPsiWindowMarkedLift
import Q484.SignedFull.DirectPsiWindowPeriod
open Q484.Height.MarkedUnit
open Q484.Geometry CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra
set_option maxRecDepth 16000
set_option synthInstance.maxSize 8192
open Q484.JointCrystal Q484.Height.ComplexFactor Q484.Height.SigmaPeriods
open Q484.Upper Q484.Height
open scoped Classical
namespace Q484.Signed.Direct
open Q484.HeightDisk MvPolynomial Q484.Crystal Q484.CrystalFull Q484.HeightGrid
open Q484.Readout Q484.Height.MarkedProjection Q484.Division Q484.Local
open NumberField IsDedekindDomain Filter Q484.Scales
open scoped NumberField
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 8000000
theorem psiWindowPeriodLift {m Δ : ℕ → ℕ} (scale : PaperScale m Δ) (a : ℕ)
    {α : ℝ} (hα : 0 < α) (p : ℕ) [hp : Fact p.Prime] :
    ∀ᶠ r in atTop,
    let recv := (m r:ℝ)*smoothR (m r)^(a+200)
    let P₀ := precision α (m r) (Δ r)
    ∀ {I F Base : Type} [LinearOrder I] [Fintype I] [Field F] [NumberField F] [Field Base] [NumberField Base]
    [Algebra Base F] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] (v : ↥(primesOverFinset place (𝓞 F))),
    ∀ {K : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] (τ : receiveField F p place v →+* K)
    (hτ : ∀ a, ‖τ a‖ = ‖a‖),
    let σ := τ.comp (algebraMap F (receiveField F p place v))
    ∀ (E : I → WeierstrassCurve ℚ) (W₀ T₀ : I → PowerSeries ℚ)
    (h1 : ∀ i, IsIntegral ℤ (E i).a₁) (h2 : ∀ i, IsIntegral ℤ (E i).a₂)
    (h3 : ∀ i, IsIntegral ℤ (E i).a₃) (h4 : ∀ i, IsIntegral ℤ (E i).a₄)
    (h6 : ∀ i, IsIntegral ℤ (E i).a₆) (hw : ∀ i, LongWEquation (E i) (W₀ i))
    (hflow : ∀ i, PowerSeries.derivative (PowerSeries.X*T₀ i) = PowerSeries.subst (PowerSeries.X*T₀ i) (longField (E i) (W₀ i))),
    let S := fun i : I => PowerSeries.map (algebraMap ℚ F)
      (scalarSeries (longX (W₀ i)⁻¹ (T₀ i) (E i).b₂))
    ∀ {K₀ : Type} [Field K₀] [NumberField K₀] [Algebra K₀ F] (g : PsiAxis I → K₀),
    let g₂ := fun t => algebraMap K₀ F (g t)
    ∀ (fixed : (Fin 2 ⊕ Fin 2) → WeierstrassCurve K₀)
    (hf1 : ∀ i, IsIntegral ℤ (fixed i).a₁)
    (hf2 : ∀ i, IsIntegral ℤ (fixed i).a₂)
    (hf3 : ∀ i, IsIntegral ℤ (fixed i).a₃)
    (hf4 : ∀ i, IsIntegral ℤ (fixed i).a₄)
    (hf6 : ∀ i, IsIntegral ℤ (fixed i).a₆)
    (hleft : ∀ i, g (.inl i) = algebraMap ℚ K₀ ((E i).c₄/12))
    (hright : ∀ j, g (.inr j) = (fixed j).c₄/12)
    {d : ℕ} [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    {N : ℕ} [NeZero N] (hN : ¬ p ∣ N)
    (e : Fin d ≃ Col I (PairIndex I))
    {K₁ : Type} [Field K₁] [NumberField K₁] [Algebra K₁ F] [DecidableEq F]
    (M₀ M₁ : ManyNodeVectorModel K₁)
    (β₀ : killedBy N (M₀.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (β₁ : killedBy N (M₁.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (C₀ C₁ : WeierstrassCurve.Affine K₁)
    (φ₀' : M₀.A.pointsOver F → WeierstrassCurve.Affine.Point (C₀.baseChange F))
    (φ₁ : M₁.A.pointsOver F → WeierstrassCurve.Affine.Point (C₁.baseChange F))
    (roots : ZMod N ≃+ killedBy N (Additive Fˣ)),
    let B₀ := fun i : PsiAxis I => (rawWindowModel M₀ M₁ i).A.pointsOver F
    let β := rawWindowBasis (I:=I) M₀ M₁ β₀ β₁
    let coord := rawWindowCoord (I:=I) M₀ M₁ β₀ β₁ C₀ C₁ φ₀' φ₁
    let root := fun a => ((roots a).val.toMul : F)
    ∀ (hroot : ∀ t, root t ^ N = 1)
    (hcoord : ∀ i (P : B₀ i), N • P = 0 → ∀ r, IsIntegral ℤ (((12*N^4:ℕ):F)*coord i P r))
    (n : ℕ) (n₁ : K₀) (hn : algebraMap K₀ F n₁ = (n:F)) (z₀ : MarkParam I (PairIndex I) → receiveField F p place v), let z := τ ∘ z₀
    ∀ (c t : I → F)
    [Nonempty (MarkParam I (PairIndex I))] {L : PsiAxis I → Type} (axis : Sigma L ≃ (PairIndex I))
    (hc : ∀ i, ‖σ (c i)‖ * (p:ℝ)^6 < 1 ∧ σ (c i) ≠ 0)
    (depth : ℕ) (hdepth : 39 ≤ depth)
    (hleft : ∀ j, ‖z (.inl j)‖ ≤ ((p:ℝ)^depth)⁻¹)
    (hsmall : ∀ i, ‖σ (c i)‖ ≤ ((p:ℝ)^25)⁻¹)
    {A : Type} (pol : A → MvPolynomial (Unit × P L) F)
    (D J₀ bits : ℕ) (hzright : ∀ i, ‖z (.inr i)‖ ≤ 1)
    (φ₀ : F →+* ℂ) (ii : F) (hii : φ₀ ii = Complex.I)
    (G : ℝ) (hG : 0 ≤ G) (hdeg : ∀ a, (pol a).totalDegree ≤ D)
    (hdy : ∀ a j, ∃ x y : ℤ, (2:F)^bits * (pol a).coeff j = (x:F)+(y:F)*ii)
    (hD : (D:ℝ) ≤ m r*smoothR (m r)^(a+7))
    (hj' : (J₀:ℝ) ≤ m r*smoothR (m r)^(a+7))
    (hprice : G+bits*Real.log 2 ≤ m r*smoothR (m r)^(a+7)),
    ∀ {G₀ : Type} [AddCommGroup G₀] (gamma : PairIndex I → K)
    (hg : ∀ j, ‖gamma j‖ < (p:ℝ)^(-(1:ℝ)/((p:ℝ)-1)))
    (R Q : G₀) (hQ : N • Q = n • R)
    (basis : killedBy N G₀ ≃+ TorsionCoords I N)
    {H : I → Type} [∀ i, AddCommGroup (H i)] (proj : ∀ i, G₀ →+ H i) (emb : ∀ i : I, B₀ (.inl i) →+ H i)
    (ht : ∀ (a : (I → ZMod N × ZMod N) × (PairIndex I → ZMod N)) (i : I), proj i (basis.symm a).val = emb i ((β (.inl i)).symm (a.1 i)).val)
    (hinj : ∀ i : I, Function.Injective (fun z : killedBy N (B₀ (.inl i)) => emb i z.val)) (hcard : 4 < N * N)
    (hR : ∀ i, proj i R = 0)
    (mark : ∀ i : I, upperMarks i → M₁.A.pointsOver F)
    {T : ∀ i : I, upperMarks i → Type} [∀ i j, AddCommGroup (T i j)]
    (pr : ∀ i j, T i j →+ M₁.A.pointsOver F) (κ : ∀ i j, (pr i j).ker ≃+ Additive Fˣ)
    (sec : ∀ i j, M₁.A.pointsOver F → T i j) (hsec : ∀ i j b, pr i j (sec i j b) = b)
    (lift : ∀ i j, G₀ →+ T i j),
    let rho := rawWindowRho C₁ mark φ₁ pr κ sec hsec (fun i j => lift i j)
    ∀ (valH : PairIndex I → G₀ → K)
    (hcenter : ∀ b (j : PairIndex I), lift j.val.1 ⟨j.val.2,j.property⟩ (basis.symm (0,b)).val =
      ((κ j.val.1 ⟨j.val.2,j.property⟩).symm (roots (b j)).val).val)
    (periods : letI := NormedField.induced F ℂ φ₀ φ₀.injective
      ∀ j : PairIndex I, WindowPeriod C₁ mark φ₁ pr κ sec hsec lift basis (proj j.val.1)
      R σ p j (gamma j) (valH j))
    (rr : (I → ZMod N × ZMod N)) (hq : ∀ i, proj i Q = emb i ((β (.inl i)).symm (rr i)).val)
    (hgamma : ∀ j, z (.inl (.inr j)) = gamma j)
    (base : G₀ → I → M₁.A.pointsOver F)
    (pv : G₀ →+ (I → M₁.E.ambientPoints F))
    (Pbase : G₀) (hbase : N • Q = Pbase),
    let tor := fun (r : ZMod N) (z : G₀) (_ : Fin 2 → M₀.A.pointsOver F) (b : Fin 2 → M₁.A.pointsOver F) =>
      hpMarkedTor pr κ sec hsec (fun i j => lift i j) r z (fun _ => b)
    let vec := ManyNodeVectorModel.vector M₀ M₁ β₀ β₁ pv
    let ok := manyNodeDoubleRows Pbase Q hbase basis β₀ β₁ e (manyNodeDoubleGood base mark)
    let values := manyNodeDoubleRows Pbase Q hbase basis β₀ β₁ e (rawWindowMoving C₁ base φ₁ vec)
    let τraw := manyNodeDoubleRows Pbase Q hbase basis β₀ β₁ e (rawWindowTorus C₁ mark φ₁ tor)
    ∀ (except : A → Finset (Multiplicative (Fin d → ZMod N)))
    (good : ∀ idx y₀, y₀ ∉ except idx → ok y₀.toAdd)
    (nz : ∀ y₀ : Multiplicative (Fin d → ZMod N), ok y₀.toAdd → ∀ j : PairIndex I,
      proj j.val.1 (orbitMarkedPoint Q basis (y₀.toAdd ∘ e.symm)) ≠ 0),
    ∃ shift : Equiv.Perm (Multiplicative (Fin d → ZMod N)),
    (∀ y₀ i, proj i (orbitMarkedPoint Q basis (y₀.toAdd ∘ e.symm)) =
      emb i (chosenManyGeneratorBase β ((shift y₀).toAdd ∘ e.symm) (.inl i))) ∧
    ((∀ (y₀ : Multiplicative (Fin d → ZMod N)), ok y₀.toAdd →
    let w := shift y₀
    let x := chosenManyGeneratorPoint e β coord root w
    let point := orbitMarkedPoint Q basis (y₀.toAdd ∘ e.symm)
    let ρ := fun j => rho j point
    let row := fun j : PairIndex I => j.val.1
    let col := fun j : PairIndex I => j.val.2
    let u := values y₀.toAdd
    ∃ (y : I → Fin 3 → K) (X₀ Y₀ b : I → ℕ → K) (Ds : I → PowerSeries K),
    (∀ i, HJet (X₀ i) (Y₀ i) (b i) (σ (g₂ (.inl i))))
    ∧ (∀ i a, ‖chosenShiftBase x σ n z i a‖ ≤ ((p:ℝ)^6)⁻¹)
    ∧ (∀ i r, σ (x (directPsiAxis i r)) = ![b i 0,X₀ i 0,Y₀ i 0] r)
    ∧ (∀ i, y i = let t := chosenShiftBase x σ n z i
      ![jetShift (X₀ i) (t 0) 0,jetShift (Y₀ i) (t 0) 0,jetShiftB (b i) (t 0) (t 1) 0])
    ∧ (∀ i r, y i r = σ (u i r))
    ∧ (∀ i, PowerSeries.map σ (S i) = scalarSeries (Ds i))

    ∧ (∀ i, ‖y i 0‖ ≤ (p:ℝ)^3 ∧ ‖y i 1‖ ≤ ((p:ℝ)^3)^2 ∧ ‖y i 2‖ ≤ (p:ℝ)^3)

    ∧ (∀ j, valH j point = hValue (initialH (Ds (row j)) (y (row j) 0) (y (row j) 1) (y (row j) 2) (σ (g₂ (.inl (row j)))))
      (z (.inl (.inl (col j,0)))))
    ∧ (∀ j,
      let a := (σ (c (col j)))⁻¹
      let v := σ (t (col j))
      let q := z (.inl (.inl (col j,0)))
      let X := y (row j) 0
      let Y := y (row j) 1
      let B := y (row j) 2
      let U := jetShift (initialX X Y B (σ (g₂ (.inl (row j))))) q 0
      let W := jetShift (initialY X Y B (σ (g₂ (.inl (row j))))) q 0
      Y^2 - 4*X^3 + 2*(σ (g₂ (.inl (row j)))/2)*X = v^2 - 4*a^3 + 2*(σ (g₂ (.inl (row j)))/2)*a ∧
      X ≠ a ∧ (X-a)^2*(U+X+a)=(Y-v)^2/4 ∧ (X-a)*(W+Y)=(Y-v)*(X-U) ∧
      jetShiftB (initialB X Y B (σ (g₂ (.inl (row j))))) q 0 0 = B - z (.inr (col j)) - (Y-v)/(2*(X-a)))) →
    ∀ idx y₀, y₀ ∉ except idx →
    let w := shift y₀
    let x := chosenManyGeneratorPoint e β coord root w
    let point := orbitMarkedPoint Q basis (y₀.toAdd ∘ e.symm)
    let ρ := fun j => rho j point
    let row := fun j : PairIndex I => j.val.1
    let col := fun j : PairIndex I => j.val.2
    let u := values y₀.toAdd
    ∀ (k : Fin d → ℕ), (∑ i, k i) ≤ J₀ →
    let f := pol idx
    let gen := rawPsiManyCoord (chosenManyGeneratorPoint e β coord root y₀) n g₂ c t row col e u
      (τraw y₀.toAdd) axis
    let xx := fun z : Fin d → ZMod N => chosenManyGeneratorPoint e β coord root (Multiplicative.ofAdd z)
    let T := psiManyChartSeries (fun i => algebraMap ℚ F ((E i).c₄/12)) n row col S axis f
    let W := chosenManyGeneratorField (I:=I) (J:=PairIndex I) (algebraMap K₀ F n₁) g₂
    let poly := fun z => jetCut ((chosenPsiSeries e row col W (xx z) (chosenTotalTerms T)
      (chosenTotalCoeff T) chosenTotalIndex k).layer c) ⌈41*P₀⌉₊
    ‖σ (Q484.Local.letterCoeff f gen k) - eval (τ ∘ z₀) (MvPolynomial.map σ (poly w.toAdd))‖ ≤
      (2:ℝ)^(-40*P₀) ∧ ‖σ (Q484.Local.letterCoeff f gen k)‖ ≤ (2:ℝ)^recv) := by
  filter_upwards [psiWindowMarkedLift scale a hα p] with r core
  intro recv P₀ I F Base _ _ _ _ _ _ _ place _ _ v K _ _ _ _ _ τ hτ σ E W₀ T₀ h1 h2 h3 h4 h6 hw hflow S
  intro K₀ _ _ _ g g₂ fixed hf1 hf2 hf3 hf4 hf6 hleft hright d _ _ N _ hN e K₁ _ _ _ _ M₀ M₁ β₀ β₁ C₀ C₁ φ₀' φ₁ roots B₀ β coord root hroot hcoord
  intro n n₁ hn z₀ z c t _ L axis hc depth hdepth hleft₀ hsmall
  intro A pol D J₀ bits hzright φ₀ ii hii G hG hdeg hdy hD hj hprice
  intro G₀ _ gamma hg R Q hQ basis H _ proj emb ht hinj hcard hR mark T _ pr κ sec hsec lift valH hcenter periods rr hq
  intro hgamma base pv Pbase hbase tor vec ok values τraw except good nz
  letI := NormedField.induced F ℂ φ₀ φ₀.injective
  have axlaw := rawWindowRho_axis C₁ mark φ₁ pr κ sec hsec lift basis roots hcenter
  have center (j : PairIndex I) (b : PairIndex I → ZMod N) :
      pr j.val.1 ⟨j.val.2,j.property⟩
        (lift j.val.1 ⟨j.val.2,j.property⟩ (basis.symm (0,b)).val) = 0 := by
    rw [hcenter b j]
    exact ((κ j.val.1 ⟨j.val.2,j.property⟩).symm (roots (b j)).val).property
  have out (j : PairIndex I) := windowPeriod_apply C₁ mark φ₁ pr κ sec hsec lift basis
      (proj j.val.1) R σ p j (gamma j) (valH j) (center j) (periods j)
  exact core place v τ hτ E W₀ T₀ h1 h2 h3 h4 h6 hw hflow g fixed hf1 hf2 hf3
    hf4 hf6 hleft hright hN e M₀ M₁ β₀ β₁ C₀ C₁ φ₀' φ₁ roots hroot hcoord n n₁ hn z₀ c t axis hc depth hdepth hleft₀
    hsmall pol D J₀ bits hzright φ₀ ii hii G hG hdeg hdy hD hj hprice gamma hg R Q hQ basis proj emb ht
    hinj hcard hR mark pr κ sec hsec (fun i j => lift i j) valH (fun j => (out j).1) axlaw
    (fun b j a ha => (out j).2 b a ha) rr hq hgamma base pv Pbase hbase except good nz
#print axioms psiWindowPeriodLift
end Q484.Signed.Direct
