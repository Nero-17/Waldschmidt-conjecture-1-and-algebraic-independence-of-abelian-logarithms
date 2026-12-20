import Q484.JointCrystal.ManyPairSelectedInput
import Q484.Stopping.TargetTowerCard
import Q484.JointCrystal.ManyPairBoxTargets
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Upper Q484.Height Q484.Crystal Q484.General
open Q484.Main (sampledIndex)
open Q484.Readout Q484.Smooth Q484.Scales Q484.Compression Q484.Stopping Q484.Tensor Filter
open scoped Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false

theorem manyPairSelectedTower {I : Type} [Fintype I] [DecidableEq I] {d n : ℕ}
    (h : Fin d ≃ Q484.CrystalFull.Letter I)
    (u : Frame ℂ) (v₀ : I → Frame ℂ) (hu : u.det ≠ 0) (hv : ∀ s, (v₀ s).det ≠ 0)
    {e : Fin (2*n) → Q484.CrystalFull.Letter I}
    {initial : Set ((Fin (2*n) → Q484.CrystalFull.Letter I) → ℤ)}
    {p b c : ℕ} {j q : ℕ → ℕ} {pool : ℕ → Finset ℕ} (hb : 0 < b)
    (hs : ∀ᶠ r in atTop, DenseSelectedAt e (pairColumn n u v₀)
      initial (2*n) p b c r (j r) (q r) (pool r))
    (hk : 2 ≤ (2*n)) {a : ℝ} (ha : 0 < a) (C z : ℝ) (d₀ : ℕ)
    (hz : 2*(((2*n:ℕ):ℝ)+65) ≤ z) (hz' : ((d₀+10:ℕ):ℝ) ≤ 10*z) :
    ∀ᶠ r in atTop,
      let F := stageSystem (pairColumn n u v₀) initial c (level b c) (cutoff b) r (j r)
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
      ∀ {w : ℕ} (A : Matrix (Fin (2*n) → Q484.CrystalFull.Letter I) (Fin w) ℤ)
        (B : Matrix (Fin w) (Fin (2*n) → Q484.CrystalFull.Letter I) ℤ),
      0 < w → w ≤ c → B * A = 1 → (∀ i y, |A y i| ≤ (2:ℤ)^Scales.count b r (j r)) →
      equationSpace ℚ F = Submodule.span ℚ (Set.range fun i => fun y => (A y i : ℚ)) →
      ∀ (enum : Fin c ≃ (Fin (2*n) → Q484.CrystalFull.Letter I)),
      ∀ [NeZero N] {T K : Type}
        [Field K] [NumberField K] {k₃ : ℕ}
        (P₀ : (↥(allSelections (Fin (2*n)) (β × Fin d)) → ZMod N) → Prop)
        [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)],
      let G := Multiplicative (Fin d → ZMod N)
      let full := collapsedFull (↥((fullSelectionIndices (Fin (2*n)) (β × Fin d))ᶜ)) (Fin (2*n) → β)
      let X₀ := Subtype P₀ × ((RetainedBox full m J × (Fin (2*n) × β → G)) × (Fin (2*n) × β → JetIndex d J₀))
      let Ξ := T × ((Fin (2*n) → ℤ) ⊕ Finset (Fin (2*n)))
      ∀ (t₀ : T) (Z : Ξ → Matrix X₀ X₀ K) (ψ : K →+* ℂ)
        (Sg : AddSubgroup ((Fin (2*n) → Q484.CrystalFull.Letter I) → ZMod N)),
      BoxStageInput (k := k₃) (m := m) (J := J) (J₀ := J₀) (G := G)
        (Equiv.arrowCongr (Equiv.refl (Fin (2*n))) h) Sg P₀ ψ M direction side ⌈R⌉₊ tol Z Wmax →
      Sg.index = m → ∀ {r₀ : ℕ}, FrequencyBudget Sg (Q484.Criterion.ColumnMap N A).range r₀ →
      BoxResolution (k := k₃) (m := m) (J := J) (J₀ := J₀) (G := G)
        Sg P₀ ψ tol Z A enum D a C (10*z) R := by

  have scale := curveBoxScales hb hs
  filter_upwards [manyPairSelectedInput (n:=n) h u v₀ hu hv hb hs hk ha C z d₀ hz hz',
    target_tower_card scale hk d] with r run size
  intro F P m D N R β J J₀ side Wmax tol M direction w A B hw hw' hBA hA hQ enum
    hn T K _ _ k₃ P₀ _ _ G full X₀ Ξ t₀ Z ψ Sg model hi r₀ hf
  have hg : Fintype.card G ≤ N^d := by
    have he : G ≃ (Fin d → ZMod N) :=
      Multiplicative.toAdd
    rw [Fintype.card_congr he, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  exact run A B hw hw' hBA hA hQ enum (G := G) (k₃ := k₃) P₀
    (size G hg P₀) t₀ Z ψ Sg model hi hf
#print axioms manyPairSelectedTower
end Q484.JointCrystal
