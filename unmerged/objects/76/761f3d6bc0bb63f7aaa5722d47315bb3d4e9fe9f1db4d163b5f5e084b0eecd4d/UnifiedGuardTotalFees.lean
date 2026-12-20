import Q484.SignedDirection.UnifiedGuardPackingRest
import Q484.SignedDirection.UnifiedGuardPackingFees
namespace Q484.JointCrystal
open Q484.Scales Q484.Stopping Q484.Smooth Q484.Compression Q484.Upper Filter
open scoped Classical
set_option maxHeartbeats 3000000
theorem unifiedGuardTotalFees {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d)
    {α s v u : ℝ} (ha : 0 < α) (hs : 0 ≤ s) (hv : 0 ≤ v)
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    (p : ℕ) [Fact p.Prime] (ext : ℕ) {γ power : ℝ} (hγ : 0 < γ) (hr : u+2 ≤ power)
    (hu : v+s+1 ≤ u) (h44 : 44 ≤ u) :
    ∀ᶠ i in atTop,
    let m := seq i
    let N := m ^ k
    let β := Fin ⌈X m^3⌉₊
    let R := smoothR m
    let P := precision α m (deg i)
    let Z := P*R^v
    let cap := P*R^u*Real.log 2
    let P₁ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let full := collapsedFull P₁ (Fin k → β)
    let T := jetOrder m + full.card*(m-1)
    ∀ [NeZero N] [Nonempty β] {G : Type} [Group G] [Fintype G]
      (q : Fin k × β → G → Fin d → ZMod N), (∀ r, Function.Bijective (q r)) →
    let w := Fintype.card (Fin k × β → G)
    let small := Real.log ((w*T.factorial : ℕ):ℝ) / Real.log 2
    small * Real.log 2 ≤ cap ∧ (T:ℝ)*Real.log ((1:ℕ):ℝ) ≤ cap ∧
    ∀ (a c : ℕ), 0 < a → (a:ℝ) ≤ R^s → (c:ℝ) ≤ R^s →
    ∀ (ball H Hbudget A logn g : ℝ),
    ball ≤ Z*Real.log 2 → H ≤ Z*Real.log 2 → Hbudget ≤ Z → A ≤ Z →
    logn ≤ Z*Real.log 2 → g ≤ Z*Real.log 2 →
    let height := logn + g
    let polyHeight := logn / Real.log 2
    let B := ⌈(ball + a*H)/Real.log 2⌉₊
    let Bp := ⌈(ball + a*height)/Real.log 2⌉₊
    ball + a*H ≤ B*Real.log 2 ∧ ball + a*height ≤ Bp*Real.log 2 ∧

    let M := (m:ℝ)*R^u
    let lift := 2 * (⌈M / (Real.log p / Real.log 2)⌉₊:ℝ) * Real.log p
    let costU := (B + Hbudget + Real.log ((a.factorial:ℝ)^c)/Real.log 2 + A)*Real.log 2
    let polyCost := (Bp + (height/Real.log 2 + polyHeight))*Real.log 2
    M*((k:ℝ)+1) ≤ (m:ℝ)*R^power ∧ M*k ≤ 40*(P-P/2) ∧
    R^(-γ)*(Module.finrank ℚ L:ℝ) < 2 ∧
    costU + 2*polyCost + lift + (small*Real.log 2 + T*Real.log ((1:ℕ):ℝ)) ≤
        (P*R^power)*Real.log 2 := by
  filter_upwards [unifiedGuardPackingFees scale hk hd ha hs hv hu h44,
    unifiedGuardPackingRest scale K L p k ext hγ ha (show 0 ≤ u by linarith) hr] with i fees rest
  intro m N β R P Z cap P₁ full T nz ne G _ _ q hq w small
  obtain ⟨hsmall,ht,fee⟩ := fees q hq
  refine ⟨hsmall,ht,?_⟩
  intro a c ha₀ hx hc ball H Hbudget A logn g hb hH hHb hA hn hg height polyHeight B Bp
  obtain ⟨hf,hg',hu₀,hp⟩ := fee a c ha₀ hx hc ball H Hbudget A logn g hb hH hHb hA hn hg
  obtain ⟨hl,slack,minor,price,_⟩ := rest
  exact ⟨hf,hg',hl,slack,minor,price _ _ small T 1 hu₀ hp hsmall ht⟩
#print axioms unifiedGuardTotalFees
end Q484.JointCrystal
