import Q484.SignedFull.SinglePaidUnitModel23
import Q484.SignedFull.SingleFourSelected24
open Q484.Height
namespace Q484.CompareFull.Split
open Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open Q484.Crystal Q484.Mixed Q484.Local
open scoped Classical
set_option maxHeartbeats 14000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

variable {F : Type} [Field F]


variable {k d m : ℕ} [NeZero (m^k)]
local notation "G" => Multiplicative (Fin d → ZMod (m^k))
local notation "β" => Fin ⌈(X m)^3⌉₊
local notation "R₀" => (Fin k × β)
local notation "A₀" => (JetIndex d (jetOrder m) × G)




open Q484.NodeVary Q484.Stopping Matrix
theorem singlePaidFourSource27 [NumberField F] {Vars : Type} [Nonempty β]
    {E : ℝ} {D w₀ : ℕ} {target : Option ℝ} {power : ℕ} {K Cside C : ℝ}
    {g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ}
    {τ : F →+* ℂ}
    {χ : G → G →* Fˣ}
    {h₀ : (Fin k → Fin d) → F} {ζ : F}
    {I : Type} [LinearOrder I] [Fintype I] [Fintype (PairIndex I)] [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] {d₀ : ℕ}
    (ix : Fin d₀ ≃ Col I (PairIndex I)) (single : Fin d ≃ SingleCol I (PairIndex I))
    (rr : I → ZMod (m^k) × ZMod (m^k)) (cc : PairIndex I → ZMod (m^k))
    (ff : (I → ZMod (m^k) × ZMod (m^k)) → PairIndex I → ZMod (m^k))
    (hf : ∀ a b, ff (a+b) = ff a + ff b)
    (sh : Equiv.Perm (Fin d → ZMod (m^k)))
    (hs : ∀ y, Multiplicative.ofAdd (sh y ∘ single.symm ∘ collapseCol ∘ ix) =
      rankArchShift ix rr cc (fun _ a _ => ff a)
        (Multiplicative.ofAdd (y ∘ single.symm ∘ collapseCol ∘ ix)))
    (hv : ∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val)
    (op : R₀ → BoundedFrequency d m → Matrix A₀ A₀ (MvPolynomial Vars F)) (y : Vars → F)
    (row col : (PairIndex I) → I) (z : MarkParam I (PairIndex I) → ℂ) (n : ℂ) (hn : n ≠ 0)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.det ≠ 0)
    (ω : ℂ) (coeff : (Fin k → Col I (PairIndex I)) → ℂ)
    (model : LocalModel D E target power K Cside C g (globalFullTransform (fun _ : Fin k =>
          ω • ((singleMatrix (markedIncrementMatrix row col z n hn Ω A hA)).submatrix single single)ᵀ)
          (fun v => coeff (selectCol ∘ single ∘ v))) τ divisionQ (fun _ => χ) h₀ ζ
      (fun r u => (op r u).map (MvPolynomial.eval y)))
    (w : (Fin k → Fin d) → MvPolynomial Vars F) (hw : ∀ i, MvPolynomial.eval y (w i) = h₀ i)
    (S : AddSubgroup ((Fin k → Fin d) → ZMod (m^k))) (hi : ∀ (γ : CoordinateAut (Fin k → Fin d) (m^k))
      (U : Submodule ℚ ((Fin k → Fin d) → ℚ)), Module.finrank ℚ U < w₀ →
      D ≤ (S.map γ.toAddEquiv.toAddMonoidHom ⊔
        (rationalLattice U).toAddSubgroup.map (reduceIntegral (m^k))).index)
    (U : Submodule ℚ ((Fin k → Fin d) → ℚ)) (hu : Module.finrank ℚ U < w₀)
    {b : ℝ} 
    (hne : U ≠ ⊥) {height : ℕ} (hb : (2:ℝ)^height ≤ b)
    (basis : ∃ r : ℕ, ∃ v : Module.Basis (Fin r) ℤ (rationalLattice U),
      (∀ i a, |(v i).val a| ≤ (2:ℤ)^height) ∧
      U = Submodule.span ℚ (Set.range fun i => fun a => ((v i).val a : ℚ)))
    (hclose : Metric.infDist (WithLp.toLp 2 ((ω^k) • (fun u : Fin k → Fin d =>
      tensorAction k (markedIncrementMatrix row col z n hn Ω A hA) coeff (selectCol ∘ single ∘ u))))
      (complexSpace U : Set (EuclideanSpace ℂ (Fin k → Fin d))) ≤ (2:ℝ)^(-((m:ℝ)^4)))
    :
    let D₁ := (singleShiftUnit23 ix single rr cc ff hf sh hs).choose
    let shift : Equiv.Perm G := ⟨fun y => Multiplicative.ofAdd (sh y.toAdd),
      fun y => Multiplicative.ofAdd (sh.symm y.toAdd), fun y => by simp, fun y => by simp⟩
    let perm := Equiv.prodCongr (Equiv.refl (JetIndex d (jetOrder m))) shift
    ∃ (g₀ : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ) (direction : (Fin k → Fin d) → ℂ),
      Four (relabelGroup g₀ S) (D:ℝ) b m direction ∧
      LocalModel D E target power K Cside C g₀ direction τ divisionQ (fun _ => χ)
        (fun i => MvPolynomial.eval y (w i)) ζ
        (fun r u => (waveShear perm (op r u)).map (MvPolynomial.eval y)) := by
  intro D₁ shift perm
  refine ⟨g*D₁, _, singleFourSelected24 single row col z n hn Ω A hA ω coeff hi U hu hne hb basis hclose g D₁, ?_⟩
  have hD : ∀ y : G, (shift y).toAdd = D₁.val.mulVec y.toAdd :=
    fun y => (singleShiftUnit23 ix single rr cc ff hf sh hs).choose_spec y.toAdd
  have moved := model.fourierShift23 shift (singleRootDual25 D₁) (g*D₁)
    (fun _ => singleRootMatrix25 ζ χ hv D₁ shift hD)
    (fun κ => singleRootFrequency25 κ g D₁)
  rw [show (fun i => MvPolynomial.eval y (w i)) = h₀ from funext hw]
  exact moved

#print axioms singlePaidFourSource27
end Q484.CompareFull.Split
