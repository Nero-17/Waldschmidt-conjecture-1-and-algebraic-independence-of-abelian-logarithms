import Q484.SignedFull.CommonRegisterFamily
import Q484.SignedFull.SplitPhysicalStationDimensions
import Q484.SignedFull.PhysicalStationRank

namespace Q484.TraceNext
open Q484.Upper Q484.Corners Q484.Criterion Q484.Compression Q484.Smooth Q484.Readout
open Q484.Tensor Q484.Scales Q484.General Q484.TraceFull Q484.ExtensionsFull Filter Asymptotics
open Q484.MovingCompare Q484.CompareFull Q484.Quant Q484.Spectral Real
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 10000000
set_option maxRecDepth 16384


open Q484.Signed
theorem splitCommonPhysicalModels {seq : ℕ → ℕ} {deg : ℕ → ℝ}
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
      ∀ {ι : Type*} [Nonempty ι] {digits : ℕ} {cap budget tol : ℝ}
        (sample : ι → Matrix (sliceWords b s × sliceEndpoint H b N s) (sliceEndpoint H b N s) ℂ),
      let rank := ⌊(Fintype.card I:ℝ)/stationWeight (smoothR m) (initial i)⌋₊
      2 / (2 : ℝ)^digits ≤ cap → 0 ≤ budget →
      (∀ j, ∃ ca ci : ℕ, physicalTileShape m (deg i) d k ca ci ∧
        RegisterModel (Fin H) (Fin ci) H b N s ca digits rank cap budget tol (sample j)) →
      ∃ copies rep : ℕ, 0 < copies ∧ 0 < rep ∧ 0 < H ∧
        logb 2 ((copies:ℝ)*rep*H) ≤ ((b*s:ℕ):ℝ) + logb 2 (Fintype.card (sliceData H b N s)) + 1/(u:ℝ)^201 ∧
        7 + 600*logb 2 u ≤ ((b*s:ℕ):ℝ)-logb 2 copies-2*logb 2 H ∧
        (rank:ℝ)/((copies:ℝ)*rep*H) ≤ ((u:ℝ)^500)⁻¹ ∧
        ∀ j, RegisterModel (Fin H) (Fin rep) H b N s copies digits rank cap budget tol (sample j) := by
  filter_upwards [splitPhysicalStationDimensions hm hdeg hr hlg hk hd ha,
    physicalStationRank (floor_scale hm hdeg hr hlg) k initial hi] with i dim fee
  refine ⟨dim.1,?_⟩
  intro E target power K Cside C S g direction Ξ F _ τ I _ _ letters H b N s hlocal
    ι hne digits cap budget tol sample rank hcap hb hreg
  let j := Classical.choice hne
  obtain ⟨_,_,hp,_⟩ := hreg j
  obtain ⟨hh,_,_,hc,_⟩ := dim.2 hlocal hp
  obtain ⟨c,r,pc,pr,hcov,hvol,hgap,reg⟩ := commonRegisterFamily
    (volume₀ := N^b) (S := ((b*s:ℕ):ℝ))
    (L := ((b*s:ℕ):ℝ) + logb 2 (Fintype.card (sliceData H b N s)))
    sample dim.1 hh hcap hb (tol := tol) (width := rank) (fun x => by
      obtain ⟨a,b',ht,hx⟩ := hreg x
      obtain ⟨_,pa,pb,_,hv,vl,gap,lo⟩ := dim.2 hlocal ht
      exact ⟨a,b',pa,pb,hv,vl,gap,lo,hx⟩)
  refine ⟨c,r,pc,pr,hh,hvol,hgap,fee hh pc pr hcov ?_,reg⟩
  unfold rank
  rw [hc]
end Q484.TraceNext

