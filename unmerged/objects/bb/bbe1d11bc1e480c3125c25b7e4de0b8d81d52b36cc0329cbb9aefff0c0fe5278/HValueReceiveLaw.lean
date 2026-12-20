import Q484.HeightFull.HValueDiskChord
import Q484.HeightFull.HJetBridge

namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
variable {K L I : Type} [NormedField K] [CharZero K] [NormedField L] [CharZero L]
  [CompleteSpace L] [IsUltrametricDist L]
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
noncomputable section

def clearedChord (f : K →+* ℂ) (T U R S A B : PowerSeries K) (xr yr slope : K) : Prop :=
    C 2 * (X^2*C (f xr) - PowerSeries.map f A) *
      (PowerSeries.map f T * PowerSeries.map f U) =
      PowerSeries.map f S * (PowerSeries.map f B - X^3*C (f yr) -
        C (2*f slope)*X*(X^2*C (f xr) - PowerSeries.map f A)) * PowerSeries.map f R

def clearedOpposite (f : K →+* ℂ) (T U S A : PowerSeries K) (xt : K) : Prop :=
    PowerSeries.map f T * PowerSeries.map f U =
      PowerSeries.map f S * PowerSeries.map f S * (PowerSeries.map f A - X^2*C (f xt))

def ReceiveLaw (f : K →+* ℂ) (g : K →+* L) (H : I → PowerSeries K)
    (S A B : PowerSeries K) (V : I → L) (s xq yq : L) (p : ℕ) : Prop :=
    (∀ i, ‖V i‖ = 1) ∧
    (∀ i j k xr yr slope, ‖g xr‖ ≤ (p:ℝ)^2 →
      clearedChord f (H i) (H j) (H k) S A B xr yr slope →
      g xr ≠ xq ∧ V i * V j = -s * (g slope + (g yr-yq)/(2*(g xr-xq))) * V k) ∧
    (∀ i j xt, clearedOpposite f (H i) (H j) S A xt →
      V i * V j = s^2 * (xq-g xt))

theorem receive_H_law (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (f : K →+* ℂ) (g : K →+* L) (H : I → PowerSeries K) (S A B : PowerSeries K)
    (W T : PowerSeries L) (a₁ b₂ : L)
    (hW : constantCoeff W = 1) (hw : ∀ n, ‖coeff n W‖ ≤ 1)
    (ht : UnitBound (p:ℝ) T) (ha₁ : coeff 1 W = -a₁)
    (ht₁ : coeff 1 T = -a₁ / 2) (hb₂ : ‖b₂‖ ≤ 1)
    (x y b : I → ℕ → L) (g₂ : L) (u v : I → L) (q : L)
    (jet : ∀ i, HJet (x i) (y i) (b i) g₂)
    (hx : ∀ i, ‖x i 0‖ ≤ (p:ℝ)^2) (hy : ∀ i, ‖y i 0‖ ≤ (p:ℝ)^2)
    (hb : ∀ i, ‖b i 0‖ ≤ (p:ℝ)^2) (hg : ‖g₂ / 2‖ ≤ (p:ℝ)^3)
    (hu : ∀ i, ‖u i‖ ≤ ((p:ℝ)^6)⁻¹) (hv : ∀ i, ‖v i‖ ≤ ((p:ℝ)^6)⁻¹)
    (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) (hn : q ≠ 0)
    (hS : PowerSeries.map g S = sSeries (longX W T b₂))
    (hA : PowerSeries.map g A = longX W T b₂)
    (hB : PowerSeries.map g B = C (-2) * ySeries (longX W T b₂))
    (hH : ∀ i, PowerSeries.map g (H i) = scalarSeries (longX W T b₂) *
      hExpSeries (hJetKernel (jetShift (x i) (u i)) (jetShiftB (b i) (u i) (v i) 0))) :
    let F := longX W T b₂
    let V := fun i => hValue (scalarSeries F *
      hExpSeries (hJetKernel (jetShift (x i) (u i)) (jetShiftB (b i) (u i) (v i) 0))) q
    ReceiveLaw f g H S A B V (q * hValue (sSeries F) q)
      (hValue F q / q^2) ((-2) * hValue (ySeries F) q / q^3) p := by
  intro F V
  have disk (i : I) := translated_specializes p W T a₁ b₂ hW hw ht ha₁ ht₁ hb₂
    (jet i) (hx i) (hy i) (hb i) hg (hu i) (hv i) hq hn
  refine ⟨fun i => (disk i).1.2,?_,?_⟩
  · intro i j k xr yr slope hxr form
    have he := chord_transfer f g (H i) (H j) (H k) S A B xr yr slope form
    rw [hS,hA,hB,hH,hH,hH] at he
    obtain ⟨hTi,⟨hAi,hunit⟩,hBi,hSi⟩ := disk i
    have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
    have hne := hValue_x_ne hp1 hn hq hAi hunit hxr
    exact ⟨hne,hValue_chord _ _ _ hn hne hTi.1 (disk j).1.1 (disk k).1.1 hSi hAi hBi he⟩
  · intro i j xt form
    have he := opposite_transfer f g (H i) (H j) S A xt form
    rw [hS,hA,hH,hH] at he
    exact hValue_opposite _ hn (disk i).1.1 (disk j).1.1 (disk i).2.2.2 (disk i).2.1.1 he

omit [CompleteSpace L] [IsUltrametricDist L] [CharZero L] in
theorem jetShift_at_zero (x : ℕ → L) : jetShift x 0 = x := by
  funext n
  unfold jetShift
  rw [tsum_eq_single 0]
  · simp
  · intro i hi
    rw [zero_pow hi,mul_zero]

theorem receive_H_zero (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (f : K →+* ℂ) (g : K →+* L) (S A B D : PowerSeries K)
    (W T : PowerSeries L) (a₁ b₂ : L)
    (hW : constantCoeff W = 1) (hw : ∀ n, ‖coeff n W‖ ≤ 1)
    (ht : UnitBound (p:ℝ) T) (ha₁ : coeff 1 W = -a₁)
    (ht₁ : coeff 1 T = -a₁ / 2) (hb₂ : ‖b₂‖ ≤ 1)
    (x y b : I → ℕ → K) (g₂ : K) (q : L)
    (jet : ∀ i, HJet (x i) (y i) (b i) g₂)
    (hx : ∀ i, ‖g (x i 0)‖ ≤ (p:ℝ)^2) (hy : ∀ i, ‖g (y i 0)‖ ≤ (p:ℝ)^2)
    (hb : ∀ i, ‖g (b i 0)‖ ≤ (p:ℝ)^2) (hg : ‖g g₂ / 2‖ ≤ (p:ℝ)^3)
    (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) (hn : q ≠ 0)
    (hS : PowerSeries.map g S = sSeries (longX W T b₂))
    (hA : PowerSeries.map g A = longX W T b₂)
    (hB : PowerSeries.map g B = C (-2) * ySeries (longX W T b₂))
    (hD : PowerSeries.map g D = scalarSeries (longX W T b₂)) :
    let F := longX W T b₂
    let H := fun i => D * hExpSeries (hJetKernel (x i) (b i 0))
    let V := fun i => hValue (scalarSeries F *
      hExpSeries (hJetKernel (g ∘ x i) (g (b i 0)))) q
    ReceiveLaw f g H S A B V (q * hValue (sSeries F) q)
      (hValue F q / q^2) ((-2) * hValue (ySeries F) q / q^3) p := by
  intro F H V
  have hz : ∀ _ : I, ‖(0 : L)‖ ≤ ((p:ℝ)^6)⁻¹ := fun _ => by rw [norm_zero]; positivity
  have hmap (i : I) : PowerSeries.map g (H i) = scalarSeries (longX W T b₂) *
      hExpSeries (hJetKernel (jetShift (g ∘ x i) 0) (jetShiftB (g ∘ b i) 0 0 0)) := by
    unfold H
    rw [(jet i).series_map g ((jet i).transport g) rfl rfl rfl D,hD]
    simp only [jetShiftB,jetShift_at_zero,ite_true,add_zero]
  have hh := receive_H_law p f g H S A B W T a₁ b₂ hW hw ht ha₁ ht₁ hb₂
    (fun i => g ∘ x i) (fun i => g ∘ y i) (fun i => g ∘ b i) (g g₂)
    (fun _ => 0) (fun _ => 0) q (fun i => (jet i).transport g) hx hy hb hg hz hz hq hn hS hA hB hmap
  simpa only [jetShiftB,jetShift_at_zero,ite_true,add_zero,Function.comp_apply] using hh

end
end Q484.HeightDisk
