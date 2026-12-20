import Q484.HeightFull.HValueReceiveLaw
import Q484.HeightFull.CommonFrame
namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
variable {K L I : Type} [NormedField K] [CharZero K] [NormedField L] [CharZero L]
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
noncomputable section

def initialX (x y b g₂ : K) := (jetExists x y b g₂).choose
def initialY (x y b g₂ : K) := (jetExists x y b g₂).choose_spec.choose
def initialB (x y b g₂ : K) := (jetExists x y b g₂).choose_spec.choose_spec.choose

theorem initial_spec (x y b g₂ : K) :
    HJet (initialX x y b g₂) (initialY x y b g₂) (initialB x y b g₂) g₂ ∧
    initialX x y b g₂ 0 = x ∧ initialY x y b g₂ 0 = y ∧ initialB x y b g₂ 0 = b :=
  (jetExists x y b g₂).choose_spec.choose_spec.choose_spec

def initialH (F : PowerSeries K) (x y b g₂ : K) :=
  scalarSeries F * hExpSeries (hJetKernel (initialX x y b g₂) b)

theorem initialH_map (f : K →+* L) (F : PowerSeries K) (x y b g₂ : K) :
    PowerSeries.map f (initialH F x y b g₂) =
      initialH (PowerSeries.map f F) (f x) (f y) (f b) (f g₂) := by
  obtain ⟨h,hx,hy,hb⟩ := initial_spec x y b g₂
  obtain ⟨h',hx',hy',hb'⟩ := initial_spec (f x) (f y) (f b) (f g₂)
  have e := h.series_map f h' (by rw [hx,hx']) (by rw [hy,hy']) (by rw [hb,hb']) (scalarSeries F)
  rw [hb,hb',series_scalar_map] at e
  exact e

variable [CompleteSpace L] [IsUltrametricDist L]

theorem receive_H_common (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (f : K →+* ℂ) (g : K →+* L) (F : PowerSeries K)
    (W T : PowerSeries L) (a₁ b₂ : L)
    (hW : constantCoeff W = 1) (hw : ∀ n, ‖coeff n W‖ ≤ 1)
    (ht : UnitBound (p:ℝ) T) (ha₁ : coeff 1 W = -a₁)
    (ht₁ : coeff 1 T = -a₁ / 2) (hb₂ : ‖b₂‖ ≤ 1)
    (x y b : I → K) (g₂ : K) (q : L)
    (hx : ∀ i, ‖g (x i)‖ ≤ (p:ℝ)^2) (hy : ∀ i, ‖g (y i)‖ ≤ (p:ℝ)^2)
    (hb : ∀ i, ‖g (b i)‖ ≤ (p:ℝ)^2) (hg : ‖g g₂ / 2‖ ≤ (p:ℝ)^3)
    (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) (hn : q ≠ 0)
    (hF : PowerSeries.map g F = longX W T b₂) :
    let F' := longX W T b₂
    ReceiveLaw f g (fun i => initialH F (x i) (y i) (b i) g₂)
      (sSeries F) F (C (-2) * ySeries F)
      (fun i => hValue (initialH F' (g (x i)) (g (y i)) (g (b i)) (g g₂)) q)
      (q * hValue (sSeries F') q) (hValue F' q / q^2) ((-2) * hValue (ySeries F') q / q^3) p := by
  have hi (i : I) := initial_spec (x i) (y i) (b i) g₂
  have h := receive_H_zero p f g (sSeries F) F (C (-2) * ySeries F) (scalarSeries F)
    W T a₁ b₂ hW hw ht ha₁ ht₁ hb₂
    (fun i => initialX (x i) (y i) (b i) g₂) (fun i => initialY (x i) (y i) (b i) g₂)
    (fun i => initialB (x i) (y i) (b i) g₂) g₂ q (fun i => (hi i).1)
    (fun i => by rw [(hi i).2.1]; exact hx i)
    (fun i => by rw [(hi i).2.2.1]; exact hy i)
    (fun i => by rw [(hi i).2.2.2]; exact hb i) hg hq hn
    (by rw [series_s_map,hF]) hF (by rw [map_mul,map_C,map_neg,map_ofNat,series_y_map,hF])
    (by rw [series_scalar_map,hF])
  have he (i : I) : g ∘ initialX (x i) (y i) (b i) g₂ =
      initialX (g (x i)) (g (y i)) (g (b i)) (g g₂) := by
    obtain ⟨hj,hx',hy',hb'⟩ := initial_spec (g (x i)) (g (y i)) (g (b i)) (g g₂)
    exact funext fun n => (((hi i).1.transport g).uniq hj
      (by simp only [Function.comp_apply,(hi i).2.1,hx'])
      (by simp only [Function.comp_apply,(hi i).2.2.1,hy'])
      (by simp only [Function.comp_apply,(hi i).2.2.2,hb']) n).1
  have eb (i : I) := (hi i).2.2.2
  simpa only [initialH,eb,he] using h

end
end Q484.HeightDisk
