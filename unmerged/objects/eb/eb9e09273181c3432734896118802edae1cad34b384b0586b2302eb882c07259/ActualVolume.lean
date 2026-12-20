import Q484.TraceNext.BasisFinal
import Q484.TraceNext.PaperState

namespace Q484.TraceNext
open Q484.Upper Q484.TraceFull Q484.Smooth Q484.Compression Q484.Corners Q484.Scales
open Q484.Tensor Q484.Readout Filter Asymptotics
open scoped Classical
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 8192

theorem actualVolume {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    {k d : ℕ} (hk : 2 ≤ k) (hdim : 0 < d) (power : ℕ)
    {c z : ℝ} (hc : ((2*(k+65):ℕ):ℝ) ≤ c) (hz : 10*c ≤ z) :
    ∀ᶠ i in atTop,
    let m := M i
    let R := smoothR m
    let α := Fin k
    let β := Fin ⌈X m^3⌉₊
    let J₀ := jetOrder m
    let J := ⌈(m:ℝ)*R^20⌉₊
    let N := m ^ k
    let b₁ := (m:ℝ)^power
    let H₁ := R^c
    let H := (2:ℝ)^H₁
    let v := (2:ℝ)^((m:ℝ)*(2*R)^z)
    ∀ [NeZero N] [Nonempty β] (S : AddSubgroup ((α → Fin d) → ZMod N)), S.index = m →
    let P₁ := ↥((fullSelectionIndices α (β × Fin d))ᶜ)
    let F₁ := collapsedFull P₁ (α → β)
    let W₀ := (α × β → JetIndex d J₀)
    let Y₁ := Subtype (allowedLabels β (S : Set ((α → Fin d) → ZMod N)))
    let T₁ := RetainedBox F₁ m J
    1 ≤ b₁ ∧ 0 ≤ H₁ ∧ 1 ≤ H ∧ H ≤ 2^m ∧ H ≤ 2^((2*R)^z) ∧ 0 ≤ v ∧
    1 + d * (b₁ * (N + (N:ℝ)*J₀)) ≤ Real.exp H₁ ∧
    ((N:ℝ)*J₀)^Fintype.card α ≤ (2:ℝ)^((2*R)^z) ∧
    0 ≤ cornerEntryBound α β (Fin d) m J ((N:ℝ)*J₀) H ∧
    cornerEntryBound α β (Fin d) m J ((N:ℝ)*J₀) H ≤ v ∧
    ∀ {G : Type} [Group G] [Fintype G] [DecidableEq G],
      (∀ r : α × β, Nonempty (G ≃ (Fin d → ZMod N))) →
      let Ω₂ := T₁ × Y₁ × (α × β → JetIndex d J₀ × G)
      let X₀ := Y₁ × ((T₁ × (α × β → G)) × W₀)
      (Fintype.card Ω₂:ℝ) *
        (Real.exp (J₀ * H₁) ^ Fintype.card (α × β) * globalProperEntryBound α β d m J b₁) ≤ v ∧
      (Fintype.card Ω₂:ℝ) *
        (globalProperEntryBound α β d m J b₁ * simplexLoss d J₀ b₁ ^ Fintype.card (α × β)) ≤ v ∧
      (Fintype.card X₀ : ℝ) ≤ 2^((m:ℝ)*(2*R)^z) := by
  have hc₁ : 1 ≤ c := le_trans (by exact_mod_cast (by omega : 1 ≤ 2*(k+65))) hc
  filter_upwards [basisFinal hm hd hr hl k d power hc hz,
    paperState (floor_scale hm hd hr hl) hk hdim hc₁,
    (smooth_top.comp hm).eventually (eventually_ge_atTop 1)] with i basis state hR
  intro m R α β J₀ J N b₁ H₁ H v nz nb S hi P₁ F₁ W₀ Y₁ T₁
  have hR' : 1 ≤ R := hR
  have hjet : J ≤ J₀ := (paper_jet_orders m k hR').1
  have hzero : 0 ≤ b₁ := by unfold b₁; positivity
  have hbase := basis (fun _ => 0) (fun _ => by simpa using hzero) J
  have hnum (n : ℕ) (hn : (n:ℝ) ≤ 2^((m:ℝ)*R^c)) :=
    hbase n 0 0 0 hjet hn zero_le_one (fun _ _ _ => by simpa using hzero)
      (fun _ _ _ => by simpa using hzero)
  obtain ⟨hb,h₁,hH,hs,hH',hv,hr₁,hP,_,_,_,hc₀,hu⟩ := hnum 0 (by simp; positivity)
  refine ⟨hb,h₁,hH,hs,hH',hv,hr₁,hP,hc₀,hu,?_⟩
  intro G _ _ _ hG Ω₂ X₀
  let e := fun r => Classical.choice (hG r)
  have hx : (Fintype.card X₀:ℝ) ≤ 2^((m:ℝ)*R^c) :=
    state S (fun r => e r) hi (fun r => (e r).bijective)
  have he : Fintype.card Ω₂ = Fintype.card X₀ :=
    basisCard (T := T₁) (Y := Y₁) (I := α × β) (G := G) (J := JetIndex d J₀)
  obtain ⟨_,_,_,_,_,_,_,_,_,hva,haa,_,_⟩ := hnum (Fintype.card Ω₂) (by rw [he]; exact hx)
  refine ⟨hva, haa, hx.trans ?_⟩
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le hR'
      (by linarith : c ≤ z)).trans (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)))
      (Nat.cast_nonneg m))

end Q484.TraceNext
