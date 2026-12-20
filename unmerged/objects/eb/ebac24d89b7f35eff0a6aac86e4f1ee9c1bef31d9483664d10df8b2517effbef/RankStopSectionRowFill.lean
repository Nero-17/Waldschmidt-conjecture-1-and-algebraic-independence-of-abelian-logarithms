import Q484.HeightFull.RankStopSectionRowSources
import Q484.HeightFull.RankStopSectionJointSpec
import Q484.HeightFull.RankStopSectionAt
import Q484.HeightFull.RankStopSectionFW
import Q484.HeightFull.RankStopSectionRows
import Q484.HeightFull.RankStopSectionDoubleGrid
import Q484.HeightFull.RankStopTowerUniform
import Q484.HeightFull.RankStopSectionGen
import Q484.HeightFull.RankStopSectionLetter
import Q484.HeightFull.RankStopSectionEndpoint
import Q484.SignedFull.DirectPsiRankStopWindow
import Q484.Scales.IdentityScale
namespace Q484.Height
open Q484.Signed.Direct
open Q484.HeightGrid Q484.Local Q484.Smooth Q484.AddChange Q484.Mixed NumberField IsDedekindDomain Q484.Division
open scoped NumberField Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
open Q484.Crystal Q484.Height Finset Q484.Readout Q484.Scales Filter
variable {I : Type} [LinearOrder I] [Fintype I] {d : ℕ}
open Q484.Height.MarkedProjection Q484.CrystalFull
open Q484.Height.ComplexFactor Q484.JointCrystal Q484.Upper Q484.Height.SigmaPeriods
open WeierstrassCurve.Affine
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true
open Q484.Geometry CategoryTheory AlgebraicGeometry Q484.MovingCompare
open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra
set_option maxRecDepth 14000
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency true
open Q484.Projection.ProjectiveChart Q484.HeightFull Q484.Main Q484.FourierCut

open Q484.PositiveSection Q484.QuantTheta Q484.CompareFull Q484.Arch
local instance sectionRowFillLabFinite {I : Type} [LinearOrder I] [Fintype I] :
    ∀ i, Fintype (Labels (upperMarks (I := I)) i) := modeLabelsFintype
open Q484.HeightFull.MarkedArchClassical Q484.ChartPhysical Q484.AddSection Q484.AddGraph
local notation "L₀" => Labels (upperMarks (I:=I))
local instance sectionRowFillIndexFinite : ∀ i, Fintype ((L₀ ∘ (psiAxisEquiv I).symm) i) :=
  fun i => modeLabelsFintype ((psiAxisEquiv I).symm i)
local notation "J" => PairIndex I
local notation "Idx" => (I ⊕ (Bool × Fin 2))
set_option maxHeartbeats 6000000
open Q484.CompareFull.Split Q484.HeightDisk Q484.ReceivingFull Q484.Signed Q484.Criterion
open scoped CategoryTheory.MonObj
theorem rankStopSectionRowFill {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] [(Ideal.span {(p : ℤ)}).IsMaximal]
    (M : ManyNodeVectorModel K) {g₂ : K}
    (data : MarkedArchClassical M.E M.e M.s M.c g₂)
    (n : ℕ) (ix : Fin d ≃ Col I J) (E₀ : EllipticChart L₀)
    {G : Type*} [AddCommGroup G] (exp : ℂ →+ G)
    (t : I → K) (imag : K) (r : ℕ) (ε : ℝ) (extra : ℕ)
    (bb : I → Fin 2 → ℂ) (γ₀ : J → ℂ) (seq : ℕ → ℕ)
    {L : Type} [Field L] [Algebra K L] (τK : L →ₐ[K] ℂ)
    (fields : ℕ → IntermediateField K L)
    [fin : ∀ i, FiniteDimensional K (fields i)] [normal : ∀ i, Normal K (fields i)]
    (β : ∀ i, killedBy (seq i^(2*r)) (M.A.pointsOver (fields i)) ≃+ ZMod (seq i^(2*r)) × ZMod (seq i^(2*r)))
    (roots : ∀ i, ZMod (seq i^(2*r)) ≃+ killedBy (seq i^(2*r)) (Additive (fields i)ˣ))
    (Wbase : WeierstrassCurve ℚ) (W₁ T₁ : PowerSeries ℚ)
    (Cp : Type) [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp] [IsUltrametricDist Cp] [NormedAlgebra ℚ_[p] Cp]
    (x : MarkParam I J → ℚ_[p]) (z₀ : I → ℚ)
    (eF b a c : ℕ) (BF : ℝ) {Δ : ℕ → ℕ} (scale : PaperScale seq Δ)
    (spec : rankStopSectionJointSpec p place data n ix E₀ exp t imag eF b a BF r ε extra c)
    (hg₂ : g₂ = algebraMap ℚ K (Wbase.c₄/12))
    (hfield : ∀ᶠ i in atTop, let F := ↥(fields i)
      letI : NumberField F := towerNumberField K (fields i)
      (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ BF*(seq i:ℝ)^eF)
    (chars : ∀ i, Multiplicative (Fin d → ZMod (seq i^(2*r))) →
      Multiplicative (Fin d → ZMod (seq i^(2*r))) →* (fields i)ˣ)
    (hdot : ∀ i x y, (chars i x y : fields i) =
      ((roots i 1).val.toMul : fields i) ^ (dotProduct x.toAdd y.toAdd).val)
    (source : rankStopSectionRowSources p place M data n ix E₀ exp t imag r ε extra bb γ₀ seq
      τK fields β roots Wbase W₁ T₁ Cp x z₀)
    [Nonempty (MarkParam I J)]
    (f : MvPolynomial (MarkIndex I J) ℚ) (choice : MarkIndex I J → ℤ)
    (u : ℕ) (j : ℕ → ℕ) (A₀ α₁ : ℝ)
    (sub : ∀ i : ℕ, AddSubgroup ((Fin (2*r) → Fin d) → ZMod (seq i^(2*r))))
    (mat : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (eqM : ∀ i, mat i = jetSymbol (algebraicMatrix ((modeColumns I).trans ix.symm)
      (fun i j => E₀.ζ (E₀.q i j)) E₀.q (fullPeriods ix.symm (twistPeriods data.Λ data.quasi) bb γ₀)
      (columnFlip ∘ ix))) :
    rankStopSectionAtInputs (fun j : J => j.val.1) (fun j : J => j.val.2)
      r f choice u j seq d c eF b (a+1+1) A₀ α₁ ix p Wbase W₁ T₁ n place K x τK fields
      (fun i => sectionMatrix (n:ℂ) ix (mat i)) sub 41 M.E M.e M.s M.c M.k β roots chars
      (L₀ ∘ (psiAxisEquiv I).symm) (windowPsiLabels I) z₀ Cp := by
  obtain ⟨C,hC,event⟩ := source
  filter_upwards [event,spec bb γ₀ scale C hC,hfield] with i site rows size
  refine @fun nz nb goal use => ?_
  let m := seq i
  let N := m^(2*r)
  letI : NeZero N := nz
  let F := ↥(fields i)
  letI : NumberField F := towerNumberField K (fields i)
  let τ₀ := (τK.comp (fields i).val).restrictScalars ℚ
  let root := fun u => ((roots i u).val.toMul : F)
  refine @site nz goal ?_
  refine @fun E grp dec alg act actB W base marks mark hv φ hf compat a' b' image pv tor P₀ Q hQ basis row
    periods g Y₀ geo hii hroot h₂ ht joint hc₀ localData => ?_
  letI : AddCommGroup E := grp
  letI : DecidableEq F := dec
  letI : Algebra F ℂ := alg
  letI : DistribMulAction (F ≃ₐ[K] F) E := act
  letI : DistribMulAction (F ≃ₐ[K] F) (M.A.pointsOver F) := actB
  have found := rows (F:=F) size M W base marks mark hv φ hf compat a' b' image pv tor P₀ Q hQ basis (β i) row root
    periods g Y₀ τ₀ geo hii hroot h₂ ht joint
  refine found.elim (fun polys h => ?_)
  refine h.elim (fun D h => ?_)
  refine h.elim (fun bits h => ?_)
  refine h.elim (fun A h => ?_)
  have coeff := rankStopSectionLetter L₀ τ₀.toRingHom imag hii polys h.2.1 h.2.2.1 h.2.2.2.1
  have both := h.2.2.2.2.2.2
  refine both.1.elim (fun bad cost => ?_)
  have per := localData bad cost.1 cost.2.1 cost.2.2.1
  choose ρ hρ geometry using per
  have half : bad.card * ⌊smoothR m⌋₊ ^ 40 ≤ Fintype.card (Multiplicative (Fin d → ZMod N)) :=
    le_trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))) cost.1
  have hg : algebraMap K F g₂ = algebraMap ℚ F (Wbase.c₄/12) := by
    rw [hg₂, ← IsScalarTower.algebraMap_apply]
  have actual := cost.2.2.2
  have left := both.2.2 (β:=Fin ⌈X m^3⌉₊) (chars i) (hdot i)
  rw [hc₀,hg] at actual left
  refine @use (fun w => MvPolynomial.rename (psiPReindex L₀) (MvPolynomial.map (algebraMap K F) (polys w)))
    bits D A (algebraMap K F imag) hii h.1 coeff.2.1 coeff.2.2.1 coeff.2.2.2 h.2.2.2.2.1 h.2.2.2.2.2.1
    bad half _ cost.2.1 (algebraMap K F ∘ t) _ _ actual _ both.2.1 ?_ ρ hρ geometry
  rw [eqM i]
  exact left
#print axioms rankStopSectionRowFill
end Q484.Height
