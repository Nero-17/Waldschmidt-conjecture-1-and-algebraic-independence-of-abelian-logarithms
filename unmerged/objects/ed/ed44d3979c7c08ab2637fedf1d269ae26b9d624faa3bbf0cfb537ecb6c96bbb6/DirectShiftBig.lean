import Q484.CompareFull.PrincipalNorm
import Q484.CompareFull.PrincipalTransport
namespace Q484.CompareFull
open Q484.Stopping Q484.Scales Q484.Smooth Q484.Compression Q484.Upper Filter
open scoped Classical
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

theorem directShiftBig {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k : ℕ} (hk : 0 < k) (d : ℕ) (A : ℝ) :
    ∀ᶠ i in atTop,
    let m := seq i
    let R := smoothR m
    let β := Fin ⌈X m ^ 3⌉₊
    let N := m^k
    let J := jetOrder m
    let L := ⌈(m:ℝ)*R^20⌉₊
    let P := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let full := collapsedFull P (Fin k → β)
    4*⌈R⌉₊^19*Fintype.card (Fin k × β)*d*(L+full.card*(m-1)) ≤ J ∧
    ∀ {G K : Type} [Group G] [Fintype G] [DecidableEq G] [Field K]
      {n : ℕ} [NeZero N] (τ : K →+* ℂ)
      (χ : Fin k × β → G → G →* Kˣ) (q : Fin k × β → G → Fin d → ZMod N)
      (hq : ∀ r, Function.Bijective (q r)) (M : Fin k → Matrix (Fin d) (Fin d) ℂ)
      (idx : Fin n ≃ Fin k × β × Fin d)
      {B : ℝ}, 1 ≤ B → B ≤ (m:ℝ)^A → (∀ a i j, ‖M a i j‖ ≤ B) →
      ∀ (ι : Fin k ↪ Fin n) (w : Fin k → ℤ), (∀ a, (w a).natAbs ≤ m) →
      ∀ a x y, ‖globalShiftIdeal τ J χ q hq (fun a => M a.1) idx (activeShift ι w) a x y‖ ≤
        (2:ℝ)^((m:ℝ)*R^45) := by
  filter_upwards [principalNorm scale hk d A,principalBig scale k d] with i norms big
  intro m R β N J L P full
  refine ⟨big,?_⟩
  intro G K _ _ _ _ n _ τ χ q hq M idx B hB hB' hM ι w hw
  obtain ⟨hH,_,_,_,hr,hz,_⟩ := norms hB hB' (zero_le_one.trans hB) hB'
  exact principalShiftNorm τ J χ q hq (fun a => M a.1) idx ι w hw
    (fun a => hM a.1) hB hH hr hz
#print axioms directShiftBig
end Q484.CompareFull
