import Q484.JointCrystal.ManyPairSelectedTower
import Q484.JointCrystal.CurveBoxResolution
import Q484.JointCrystal.CurveBoxSampling
import Q484.JointCrystal.CurveStableData
namespace Q484.JointCrystal
open Q484.Upper Q484.Height Q484.Crystal Q484.General
open Q484.Main (sampledIndex integralSolutions)
open Q484.Readout Q484.Smooth Q484.Scales Q484.Compression Q484.Stopping Q484.Tensor Filter
open scoped Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false

theorem manyPairEvent {I : Type} [Fintype I]
    [DecidableEq I] {d n : ℕ}
    (h : Fin d ≃ Q484.CrystalFull.Letter I)
    (u : Q484.CrystalFull.Frame ℂ) (v₀ : I → Q484.CrystalFull.Frame ℂ) (hu : u.det ≠ 0) (hv : ∀ i, (v₀ i).det ≠ 0)
    
    {e : Fin (2*n) → Q484.CrystalFull.Letter I}
    {initial : Set ((Fin (2*n) → Q484.CrystalFull.Letter I) → ℤ)}
    {p b c : ℕ} {j q : ℕ → ℕ} {pool : ℕ → Finset ℕ} (hb : 0 < b)
    (hs : ∀ᶠ r in atTop, DenseSelectedAt e (Q484.CrystalFull.pairColumn n u v₀)
      initial (2*n) p b c r (j r) (q r) (pool r))
    (hk : 2 ≤ (2*n)) {a : ℝ} (ha : 0 < a) (C z : ℝ) (d₀ : ℕ)
    (hz : 2*(((2*n:ℕ):ℝ)+65) ≤ z) (hz' : ((d₀+10:ℕ):ℝ) ≤ 10*z) :
    ∀ᶠ r in atTop,
      let F := stageSystem (Q484.CrystalFull.pairColumn n u v₀) initial c (level b c) (cutoff b) r (j r)
      let P := pool r
      let m := sampledIndex F P (q r)
      let D := degree b r (j r)
      let N := m^(2*n)
      let R := smoothR m
      let β := Fin ⌈X m^3⌉₊
      let J := jetOrder m
      let J₀ := m*⌈R⌉₊^((2*n)+65)
      let side := ⌊(m:ℝ)*(D:ℝ)^(2*a)*R^C⌋₊
      let Wmax := (2:ℝ)^((m:ℝ)*R^((d₀+10:ℕ):ℝ))
      let tol := (2:ℝ)^(-3*precision a m D)
      let M := fun _ : Fin (2*n) => manyBoxBasis h u v₀
      let direction := pureCoordinates (2*n) (manyDirection I ℂ ∘ h)
      ∃ (w : ℕ) (A : Matrix (Fin (2*n) → Q484.CrystalFull.Letter I) (Fin w) ℤ)
        (B : Matrix (Fin w) (Fin (2*n) → Q484.CrystalFull.Letter I) ℤ),
      0 < w ∧ w ≤ c ∧ B * A = 1 ∧ (∀ i y, |A y i| ≤ (2:ℤ)^Scales.count b r (j r)) ∧
      equationSpace ℚ F = Submodule.span ℚ (Set.range fun i => fun y => (A y i : ℚ)) ∧
      (Q484.Criterion.ColumnMap N A).range = (integralSolutions F).toAddSubgroup.map (reduceIntegral N) ∧
      ∀ (enum : Fin c ≃ (Fin (2*n) → Q484.CrystalFull.Letter I)),
      ∀ [NeZero N] {T K : Type}
        [Field K] [NumberField K] {k₃ : ℕ}
        (P₀ : (↥(allSelections (Fin (2*n)) (β × Fin d)) → ZMod N) → Prop)
        [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)],
      let G := Multiplicative (Fin d → ZMod N)
      let full := collapsedFull (↥((fullSelectionIndices (Fin (2*n)) (β × Fin d))ᶜ)) (Fin (2*n) → β)
      let X₀ := Subtype P₀ × ((RetainedBox full m J × (Fin (2*n) × β → G)) × (Fin (2*n) × β → JetIndex d J₀))
      let Ξ := T × ((Fin (2*n) → ℤ) ⊕ Finset (Fin (2*n)))
      ∀ [∀ l : ↥P, Fact l.val.Prime] (haux : q r ∣ N) (hd : ∀ l : ↥P, l.val ∣ N)
        (W : ∀ l : ↥P, Submodule (ZMod l.val) ((Fin (2*n) → Q484.CrystalFull.Letter I) → ZMod l.val))
        (hc : ∀ l : ↥P, IsCompl (reducedEquationLattice l.val F) (W l))
        (f : ∀ l : ↥P, W l →ₗ[ZMod l.val] reducedEquationLattice l.val F),
      let S₀ := samplingSubgroup e P haux hd (fun l => pulledGraph (hc l) (f l))
      S₀.index = m ∧ ¬ p ∣ m ∧
      (∀ [Fintype S₀], sampledBounds (Q484.CrystalFull.pairColumn n u v₀) m (2*n) N S₀) ∧
      ∀ {Γ : Type} [Group Γ] (σ : Γ →* CoordinateAut (Fin (2*n) → Q484.CrystalFull.Letter I) N),
      ∀ (g : Γ) (t y : ℕ), 0 < t → 0 < y → (∀ l ∈ P, y ≤ l) →
      complementEvent (fun l : ↥P => reducedEquationLattice l.val F) W hc
        (fun l => reduceRepresentation (hd l) σ) t g f →
      let Sg := S₀.map (σ g).toAddEquiv.toAddMonoidHom
      g ≠ 1 ∧ Sg.index = m ∧ y^t ≤ (Sg ⊔ (Q484.Criterion.ColumnMap N A).range).index ∧
      ∀ (t₀ : T) (Z : Ξ → Matrix X₀ X₀ K) (ψ : K →+* ℂ),
      BoxStageInput (k := k₃) (m := m) (J := J) (J₀ := J₀) (G := G)
        (Equiv.arrowCongr (Equiv.refl (Fin (2*n))) h) Sg P₀ ψ M direction side ⌈R⌉₊ tol Z Wmax →

      BoxResolution (k := k₃) (m := m) (J := J) (J₀ := J₀) (G := G)
        Sg P₀ ψ tol Z A enum D a C (10*z) R := by

  filter_upwards [manyPairSelectedTower h u v₀ hu hv hb hs hk ha C z d₀ hz hz',hs] with r run sel
  intro F P m D N R β J J₀ side Wmax tol M direction
  obtain ⟨w,A,B,hw,hw',hBA,hA,hQ,hmod⟩ := curveBoxSplit sel
  refine ⟨w,A,B,hw,hw',hBA,hA,hQ,(hmod N).2,?_⟩
  intro enum hn T K _ _ k₃ P₀ _ _ G full X₀ Ξ primes haux hd W hc f S₀
  obtain ⟨_,_,_,_,_,_,_,_,sampling⟩ := sel.sampling
  obtain ⟨hi,hp,hbnd⟩ := sampling _ (fun l => pulledGraph_complement (hc l) (f l))
  refine ⟨hi,hp,by intro inst; exact hbnd,?_⟩
  intro Γ _ σ g t y ht hy hl he Sg
  obtain ⟨hne,hfreq⟩ := actual_event_budget e P haux hd F W hc σ t f y ht hy hl g he
  have hi' : Sg.index = m := (latticeIndex S₀ (σ g).toAddEquiv).trans hi
  refine ⟨hne,hi',?_,?_⟩
  · rw [(hmod N).2]
    exact hfreq.1
  · intro t₀ Z ψ model
    refine run A B hw hw' hBA hA hQ enum (k₃ := k₃) P₀ t₀ Z ψ Sg model hi' (r₀ := y^t) ?_
    rw [(hmod N).2]
    exact hfreq
#print axioms manyPairEvent
end Q484.JointCrystal

