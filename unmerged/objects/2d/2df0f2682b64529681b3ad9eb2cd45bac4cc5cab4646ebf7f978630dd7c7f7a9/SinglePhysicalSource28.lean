import Q484.SignedFull.SingleTowerPricedPhysical83
import Q484.SignedFull.SinglePaidFourSource27
import Q484.SignedFull.SingleFourSelected24
open Q484.Height Q484.Signed.Direct Q484.Height.MarkedProjection Q484.Main Q484.HeightDisk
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


variable {r d m : ℕ}
local notation "G" => Multiplicative (Fin d → ZMod (m^(2*r)))
local notation "β" => Fin ⌈(X m)^3⌉₊
local notation "R₀" => (Fin (2*r) × β)
local notation "A₀" => (JetIndex d (jetOrder m) × G)




open Q484.NodeVary Q484.Stopping Matrix
theorem singlePhysicalSource28 [NeZero (m^(2*r))] [NumberField F]  [Nonempty β]
    {E : ℝ} {D w₀ : ℕ} {target : Option ℝ} {power : ℕ} {K Cside C : ℝ}
    {g : (Matrix (Fin d) (Fin d) (ZMod (m^(2*r))))ˣ}
    {τ : F →+* ℂ}
    {χ : G → G →* Fˣ}
     {ζ : F}
    {I : Type} [LinearOrder I] [Fintype I] [Fintype (PairIndex I)] [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] {d₀ : ℕ}
    (ix : Fin d₀ ≃ Col I (PairIndex I)) (single : Fin d ≃ SingleCol I (PairIndex I))
    (rr : I → ZMod (m^(2*r)) × ZMod (m^(2*r))) (cc : PairIndex I → ZMod (m^(2*r)))
    (ff : (I → ZMod (m^(2*r)) × ZMod (m^(2*r))) → PairIndex I → ZMod (m^(2*r)))
    (hf : ∀ a b, ff (a+b) = ff a + ff b)
    (sh : Equiv.Perm (Fin d → ZMod (m^(2*r))))
    (hs : ∀ y, Multiplicative.ofAdd (sh y ∘ single.symm ∘ collapseCol ∘ ix) =
      rankArchShift ix rr cc (fun _ a _ => ff a)
        (Multiplicative.ofAdd (y ∘ single.symm ∘ collapseCol ∘ ix)))
    (hv : ∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val)
    (op : R₀ → BoundedFrequency d m → Matrix A₀ A₀ (MvPolynomial (MarkParam I (PairIndex I)) F)) (y : MarkParam I (PairIndex I) → F)
    (row col : (PairIndex I) → I) (z : MarkParam I (PairIndex I) → ℂ) (n : ℂ) (hn : n ≠ 0)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.det ≠ 0)
    (ω : ℂ) (f : MvPolynomial (MarkIndex I (PairIndex I)) ℚ) (a : MarkIndex I (PairIndex I) → ℤ) :
    let coeff := fun j => τ (MvPolynomial.eval y (coefficients row col r f a F j))
    let w := fun i : Fin (2*r) → Fin d => coefficients row col r f a F (selectCol ∘ single ∘ i)
    let h₀ := fun i => MvPolynomial.eval y (w i)
    ∀
    (model : LocalModel D E target power K Cside C g (globalFullTransform (fun _ : Fin (2*r) =>
          ω • ((singleMatrix (markedIncrementMatrix row col z n hn Ω A hA)).submatrix single single)ᵀ)
          (fun v => coeff (selectCol ∘ single ∘ v))) τ divisionQ (fun _ => χ) h₀ ζ
      (fun r u => (op r u).map (MvPolynomial.eval y)))

    (S : AddSubgroup ((Fin (2*r) → Fin d) → ZMod (m^(2*r)))) (hi : ∀ (γ : CoordinateAut (Fin (2*r) → Fin d) (m^(2*r)))
      (U : Submodule ℚ ((Fin (2*r) → Fin d) → ℚ)), Module.finrank ℚ U < w₀ →
      D ≤ (S.map γ.toAddEquiv.toAddMonoidHom ⊔
        (rationalLattice U).toAddSubgroup.map (reduceIntegral (m^(2*r)))).index)
    (U : Submodule ℚ ((Fin (2*r) → Fin d) → ℚ)) (hu : Module.finrank ℚ U < w₀)
    {b : ℝ} 
    (hne : U ≠ ⊥) {height : ℕ} (hb : (2:ℝ)^height ≤ b)
    (basis : ∃ r : ℕ, ∃ v : Module.Basis (Fin r) ℤ (rationalLattice U),
      (∀ i a, |(v i).val a| ≤ (2:ℤ)^height) ∧
      U = Submodule.span ℚ (Set.range fun i => fun a => ((v i).val a : ℚ)))
    (hclose : Metric.infDist (WithLp.toLp 2 ((ω^(2*r)) • (fun u : Fin (2*r) → Fin d =>
      tensorAction (2*r) (markedIncrementMatrix row col z n hn Ω A hA) coeff (selectCol ∘ single ∘ u))))
      (complexSpace U : Set (EuclideanSpace ℂ (Fin (2*r) → Fin d))) ≤ (2:ℝ)^(-((m:ℝ)^4)))
    ,
    let D₁ := (singleShiftUnit23 ix single rr cc ff hf sh hs).choose
    let shift : Equiv.Perm G := ⟨fun y => Multiplicative.ofAdd (sh y.toAdd),
      fun y => Multiplicative.ofAdd (sh.symm y.toAdd), fun y => by simp, fun y => by simp⟩
    let perm := Equiv.prodCongr (Equiv.refl (JetIndex d (jetOrder m))) shift
    ∃ (g₀ : (Matrix (Fin d) (Fin d) (ZMod (m^(2*r))))ˣ) (direction : (Fin (2*r) → Fin d) → ℂ),
      Four (relabelGroup g₀ S) (D:ℝ) b m direction ∧
      LocalModel D E target power K Cside C g₀ direction τ divisionQ (fun _ => χ)
        (fun i => MvPolynomial.eval y (w i)) ζ
        (fun r u => (waveShear perm (op r u)).map (MvPolynomial.eval y)) := by
  intro coeff w h₀ model S hi U hu b hne height hb basis hclose
  exact singlePaidFourSource27 ix single rr cc ff hf sh hs hv op y row col z n hn Ω A hA ω coeff
    model w (fun _ => rfl) S hi U hu hne hb basis hclose

#print axioms singlePhysicalSource28
end Q484.CompareFull.Split


