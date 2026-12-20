import Q484.CrystalFull.ManyArithmeticRegisterJet
import Q484.CrystalFull.ManyArithmeticRegisterShift
namespace Q484.CrystalFull
open Q484.Crystal Q484.JointCrystal Q484.Signed.Direct Q484.Criterion Q484.Tensor Q484.Readout
open Q484.Mixed Q484.Smooth Q484.Arch Q484.Local Matrix
open Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Spectral Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open Q484.CompareFull Q484.CompareFull.Split
open scoped Classical
set_option maxHeartbeats 7600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384
variable {F G : Type} [Field F] [NumberField F] [Group G] [Fintype G] [DecidableEq G]
variable {k d m : ℕ} [NeZero (m^k)]
local notation "β" => Fin ⌈(X m)^3⌉₊
local notation "R₀" => (Fin k × β)
local notation "A₀" => (JetIndex d (jetOrder m) × G)

theorem many_arithmetic_register_letters [Nonempty β]
    {ι I J₀ C₀ : Type} [DecidableEq (Col I J₀)] [Fintype ι] [Fintype I] [Fintype J₀]
    [Fintype C₀] [Fintype (Col I J₀)] {L : ℕ}
    (curve : I → C₀) (u₀ : C₀) (n₀ : ℕ) (row col : J₀ → I)
    (χ₀ q₀ : I → MvPolynomial (FinalParam I J₀ C₀) F)
    (label : ι → I ⊕ Fin 2) (e : Fin d ≃ Col I J₀)
    (x : FinalParam I J₀ C₀ → Fin L)
    (c : ι → C₀) (hc : ∀ i, c i = (label i).elim curve (fun _ => u₀))
    (A : C₀ → Polynomial F) (z : R₀ → G → ι × Fin 3 → F)
    (Q : R₀ → BoundedFrequency d m → MvPolynomial (ι × Fin 3) F)
    {D E : ℝ} {target : Option ℝ} {power : ℕ} {K Cside C : ℝ}
    (g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ)
    (direction : (Fin k → Fin d) → ℂ) (φ : F →+* ℂ)
    (q : R₀ → G → Fin d → ZMod (m^k)) (χ : R₀ → G → G →* Fˣ)
    (h₀ : (Fin k → Fin d) → F) (ζ : F)
    (hk : 0 < k) (S : AddSubgroup ((Fin k → Fin d) → ZMod (m^k))) (hindex : S.index = m)
    (idx : Fin (k*(⌈(X m)^3⌉₊*d)) ≃ Fin k × β × Fin d)
    (hq : ∀ r, Function.Bijective (q r)) (hχ : ∀ r, Function.Injective (χ r)) :
    let marks := fun i => gridNode ℂ (x (.inl i))
    let U := shiftedFrame (fun j => x (.inr j))
    let T := fun r y => jetPointFamily (φ ∘ z r y) (fun i => φ ((A (c i)).eval 0)/2)
      (fun i j => U (c i) *ᵥ finalSourceVector n₀ marks (label i) (e j))
    let node := fun i => ((x i).val:F) + (finalJetOffset L i:F)
    let new := fun r u => productJet (jetOrder m) (fun y j => finalJetPolynomial curve u₀ n₀ row col
      χ₀ q₀ label e (fun i => (A (c i)).eval 0/2) (z r y) (Q r u) j)
    let R := smoothR m
    let P := (m:ℝ)*D^(2*exponent d k)
    ∀ (κ : (ZMod (m^k))ˣ) (M V : Fin k → Matrix (Fin d) (Fin d) ℂ)
      (B : ℕ) (Cell : Type) (cell : R₀ → A₀ → Cell)
      (mat : R₀ → BoundedFrequency d m → Matrix A₀ A₀ ℂ),
    let q' := globalFrequencies κ (↑g⁻¹) q
    φ ζ = ZMod.stdAddChar κ.val →
    (∀ t, V t * M t = 1) → globalFullTransform M (φ ∘ h₀) = direction →
    (∀ i, ‖φ (h₀ i)‖ ≤ (m:ℝ)^power) →
    (∀ t i j, ‖M t i j‖ ≤ (m:ℝ)^power) →
    (∀ t i j, ‖V t i j‖ ≤ (m:ℝ)^power) →
    1 ≤ B → (B:ℝ) ≤ P*R^Cside →
    (∀ r a b, cell r a = cell r b → ∀ j,
      (singleFreq (q' r) a j - singleFreq (q' r) b j).natAbs ≤ B) →
    (∀ r u i j, mat r u i j ≠ 0 → cell r i = cell r j) →
    (∀ r u i j, ‖mat r u i j‖ ≤ 2^(P*R^C)) →
    (∀ r u,
      let left := productJet (jetOrder m) (fun y j => MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm j)
        (MvPolynomial.aeval (T r y) (MvPolynomial.map φ (Q r u))))
      let change := simplexSampleU (RingHom.id ℂ) (Q484.CompareFull.Split.localCharacter φ (χ r)) (jetOrder m) (M r.1) (q' r)
      let back := simplexSampleD (RingHom.id ℂ) (Q484.CompareFull.Split.localCharacter φ (χ r)) (jetOrder m) (V r.1) (q' r)
      ∃ low err : Matrix A₀ A₀ ℂ,
      left - change * mat r u * back = low + err ∧
      (low.rank:ℝ) ≤ K*(R^30)⁻¹*Fintype.card A₀ ∧
      ∀ i j, ‖err i j‖ ≤ (2:ℝ)^(-(P*R^(target.elim 2 (fun t => max (E+3) t + 4))))) →
    let P₁ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let full := collapsedFull P₁ (Fin k → β)
    let J := ⌈(m:ℝ)*(smoothR m)^20⌉₊
    let H := Fintype.card (JetIndex (fullᶜ).card J × (((P₁ → ZMod (m^k)) ×
      (R₀ → JetIndex d (jetOrder m))) × (Fin (k*(⌈(X m)^3⌉₊*d)) → Fin (m^k))))
    let labels := allowedLabels β (S : Set ((Fin k → Fin d) → ZMod (m^k)))
    let state := Subtype labels × ((RetainedBox full m J × (R₀ → G)) × (R₀ → JetIndex d (jetOrder m)))
    let w := fun i => (MvPolynomial.C (h₀ i) : MvPolynomial (FinalParam I J₀ C₀) F)
    Q484.CompareFull.Split.LocalizedLetters D E target power K Cside C S g direction φ state
      (fun a => (modelReplacement labels full m J (jetOrder m) new w χ ζ q a).map (MvPolynomial.eval node))
      H (d^k*full.card) (m^k) (gridS k m) := by
  intro marks U T node new R P κ M V B Cell cell mat q' hζ hinv hdir h₀' hM hV hB hside hdiam hcell hmat
    action P₁ full J H labels state w
  have model : Q484.CompareFull.Split.LocalModel D E target power K Cside C g direction φ q χ h₀ ζ
      (fun r u => (new r u).map (MvPolynomial.eval node)) := by
    refine ⟨κ,M,V,B,Cell,cell,mat,hζ,hinv,hdir,h₀',hM,hV,hB,hside,hdiam,hcell,hmat,?_⟩
    intro r u
    have ev := many_arithmetic_register_jet φ (jetOrder m) curve u₀ n₀ row col χ₀ q₀ label e x c hc A (z r) (Q r u)
    dsimp only at ev
    dsimp only [new,node]
    rw [ev]
    exact action r u
  refine model.localizedOfEq hk S hindex idx hq hχ _ ?_
  intro a
  have he := modelReplacement_eval labels full m J (jetOrder m) new w χ ζ q node a
  have hw : (fun i => MvPolynomial.eval node (w i)) = h₀ := by funext i; simp [w]
  rw [hw] at he
  exact he

#print axioms many_arithmetic_register_letters
end Q484.CrystalFull

