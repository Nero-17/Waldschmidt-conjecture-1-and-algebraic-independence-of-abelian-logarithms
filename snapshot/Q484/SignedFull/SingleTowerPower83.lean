import Q484.SignedFull.SplitLocalModel
namespace Q484.CompareFull.Split
open Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open scoped Classical
set_option maxHeartbeats 14000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

variable {F G : Type} [Field F] [Group G] [Fintype G] [DecidableEq G]

variable {k d m : ℕ} [NeZero (m^k)]
local notation "β" => Fin ⌈(X m)^3⌉₊
local notation "R₀" => (Fin k × β)
local notation "A₀" => (JetIndex d (jetOrder m) × G)

theorem LocalModel.raisePower
    {D E : ℝ} {target : Option ℝ} {power : ℕ} {K Cside C : ℝ}
    {g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ}
    {direction : (Fin k → Fin d) → ℂ} {τ : F →+* ℂ}
    {q : R₀ → G → Fin d → ZMod (m^k)} {χ : R₀ → G → G →* Fˣ}
    {h₀ : (Fin k → Fin d) → F} {ζ : F}
    {left : R₀ → BoundedFrequency d m → Matrix A₀ A₀ F}
    (model : LocalModel D E target power K Cside C g direction τ q χ h₀ ζ left)
    {power' : ℕ} (hm : 1 ≤ m) (hle : power ≤ power') :
    LocalModel D E target power' K Cside C g direction τ q χ h₀ ζ left := by
  obtain ⟨κ,M,V,B,Cell,cell,mat,hκ,hinv,hdir,hh,hM,hV,rest⟩ := model
  have h : (m:ℝ)^power ≤ (m:ℝ)^power' :=
    pow_le_pow_right₀ (by exact_mod_cast hm) hle
  exact ⟨κ,M,V,B,Cell,cell,mat,hκ,hinv,hdir,fun i => (hh i).trans h,
    fun t i j => (hM t i j).trans h,fun t i j => (hV t i j).trans h,rest⟩

open Filter
theorem uniformFramePower83 {S : Type} [Fintype S] (claim : S → ℕ → ℕ → Prop)
    (perFrame : ∀ s, ∃ p, ∀ᶠ i in atTop, claim s p i) :
    ∃ power : ℕ, ∀ᶠ i in atTop, ∀ s, ∃ p ≤ power, claim s p i := by
  choose p hp using perFrame
  refine ⟨Finset.univ.sup p,?_⟩
  filter_upwards [Filter.eventually_all.mpr hp] with i hi
  exact fun s => ⟨p s,Finset.le_sup (f:=p) (Finset.mem_univ s),hi s⟩
#print axioms LocalModel.raisePower
#print axioms uniformFramePower83
end Q484.CompareFull.Split