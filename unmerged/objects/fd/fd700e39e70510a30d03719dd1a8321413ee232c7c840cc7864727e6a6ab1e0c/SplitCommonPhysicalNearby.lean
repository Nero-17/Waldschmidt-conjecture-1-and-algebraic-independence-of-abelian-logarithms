import Q484.SignedFull.SplitCommonPhysicalModels
import Q484.SignedFull.RegisterMono
namespace Q484.TraceNext
open Q484.Upper Q484.Corners Q484.Criterion Q484.Compression Q484.Smooth Q484.Readout
open Q484.Tensor Q484.Scales Q484.General Q484.TraceFull Q484.ExtensionsFull Filter Asymptotics
open Q484.MovingCompare Q484.CompareFull Q484.Quant Q484.Spectral Real
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 10000000
set_option maxRecDepth 16384


open Q484.Signed
theorem splitCommonPhysicalNearby {seq : ℕ → ℕ} {deg : ℕ → ℝ}
    (hm : Tendsto seq atTop atTop) (hdeg : Tendsto deg atTop atTop)
    (hr : (fun i => Real.log (smoothR (seq i))) =o[atTop] (fun i => Real.log (deg i)))
    (hlg : (fun i => Real.log (deg i)) =o[atTop] (fun i => Real.log (seq i : ℝ)))
    {k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (ha : 0 < exponent d k)
    (initial : ℕ → ℝ)
    (hi : ∀ c : ℝ, initial =o[atTop] (fun i => (auxU k (seq i):ℝ)^(-c))) :
    ∀ᶠ i in atTop,
    let m := seq i
    let u := auxU k m
    40 ≤ u ∧ ∀ {E : ℝ} {target : Option ℝ} {power : ℕ} {K Cside C : ℝ}
      {S : AddSubgroup ((Fin k → Fin d) → ZMod (m^k))}
      {g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ}
      {direction : (Fin k → Fin d) → ℂ}
      {Ξ F : Type} [Field F] {τ : F →+* ℂ}
      {I : Type} [Fintype I] [DecidableEq I] {letters : Ξ → Matrix I I F}
      {H b N s : ℕ},
      Q484.CompareFull.Split.LocalizedLetters (deg i) E target power K Cside C S g direction τ I letters H b N s →

      ∀ {ι Z : Type*} [Nonempty ι] [NormedAddCommGroup Z] {bound tol price : ℝ}
        (sample : ι → Z → Matrix (sliceWords b s × sliceEndpoint H b N s) (sliceEndpoint H b N s) ℂ)
        (targetNode : ι → Z) (radius : ℝ),
      let rank := ⌊(Fintype.card I:ℝ)/stationWeight (smoothR m) (initial i)⌋₊
      let cap := (2:ℝ)^((m:ℝ)^12)
      0 ≤ bound →
      (∀ j, ‖targetNode j‖ + radius ≤ bound) →
      (∀ j y, ‖y‖ ≤ bound → ∃ ca ci : ℕ, physicalTileShape m (deg i) d k ca ci ∧
        RegisterModel (Fin H) (Fin ci) H b N s ca (m^11) rank cap cap tol (sample j y)) →
      ∃ copies rep : ℕ, 0 < copies ∧ 0 < rep ∧ 0 < H ∧
        logb 2 ((copies:ℝ)*rep*H) ≤ ((b*s:ℕ):ℝ) + logb 2 (Fintype.card (sliceData H b N s)) + 1/(u:ℝ)^201 ∧
        7 + 600*logb 2 u ≤ ((b*s:ℕ):ℝ)-logb 2 copies-2*logb 2 H ∧
        (rank:ℝ)/((copies:ℝ)*rep*H) ≤ ((u:ℝ)^500)⁻¹ ∧
        ∀ j y, ‖targetNode j - y‖ ≤ radius →
          RegisterModel (Fin H) (Fin rep) H b N s copies (m^14) rank cap (max cap price) tol (sample j y) := by
  filter_upwards [splitCommonPhysicalModels hm hdeg hr hlg hk hd ha initial hi,hm.eventually (eventually_ge_atTop 1)] with i dim hm₁
  refine ⟨dim.1,?_⟩
  intro E target power K Cside C S g direction Ξ F _ τ I _ _ letters H b N s hlocal
    ι Z hne _ bound tol price sample targetNode radius rank cap hb ht hreg
  letI : Nonempty {y : Z // ‖y‖ ≤ bound} := ⟨⟨0,by simpa using hb⟩⟩
  let family := fun z : ι × {y : Z // ‖y‖ ≤ bound} => sample z.1 z.2.val
  have hc : 2 / (2:ℝ)^(seq i ^ 11) ≤ cap := by
    have hpow : (1:ℝ) ≤ 2^(seq i ^ 11) := one_le_pow₀ (by norm_num)
    refine (div_le_self (by norm_num) hpow).trans ?_
    exact by
      unfold cap
      have he := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (one_le_pow₀ (show (1:ℝ) ≤ seq i by exact_mod_cast hm₁) (n:=12))
      simpa only [Real.rpow_one] using he
  obtain ⟨c,r,pc,pr,ph,hv,hg,hr,reg⟩ :=
    dim.2 hlocal family hc (show 0 ≤ cap by unfold cap; positivity)
      (fun z => hreg z.1 z.2.val z.2.property)
  refine ⟨c,r,pc,pr,ph,hv,hg,hr,fun j y hy => ?_⟩
  have hy' : ‖y‖ ≤ bound := by
    have he := norm_sub_le (targetNode j) (targetNode j-y)
    rw [sub_sub_cancel] at he
    exact he.trans ((add_le_add le_rfl hy).trans (ht j))
  exact (reg (j,⟨y,hy'⟩)).mono_price price
end Q484.TraceNext

