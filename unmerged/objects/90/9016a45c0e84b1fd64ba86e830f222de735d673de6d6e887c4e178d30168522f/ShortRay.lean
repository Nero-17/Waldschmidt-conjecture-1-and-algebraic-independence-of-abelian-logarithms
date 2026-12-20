import Q484.Signed.SigmaRaySum
import Q484.Signed.SigmaGermPoint
import Q484.Signed.SigmaGermOps
import Q484.Signed.SigmaGermOrigin
import Q484.Crystal.Chord

namespace Q484.Signed
open PowerSeries Filter Topology Q484.Crystal WeierstrassCurve.Affine

variable {K : Type*} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
    [CompleteSpace K] [DecidableEq K]

private theorem short_sub_germ {x y : LaurentSeries K} {z a b : K}
    (hx : SigmaGermValue x z a) (hy : SigmaGermValue y z b) :
    SigmaGermValue (x-y) z (a-b) := by
  simpa only [map_neg,map_one,neg_one_mul,sub_eq_add_neg] using
    hx.add ((SigmaGermValue.const z (-1)).mul hy)

private theorem short_eval_chord (E : WeierstrassCurve K)
    {x y u v r s : LaurentSeries K} {z X Y U V R S : K} (hz : z ≠ 0)
    (hx : SigmaGermValue x z X) (hy : SigmaGermValue y z Y)
    (hu : SigmaGermValue u z U) (hv : SigmaGermValue v z V)
    (hr : SigmaGermValue r z R) (hs : SigmaGermValue s z S)
    (ch : chordEquations (E.map (algebraMap K (LaurentSeries K))) x y u v r s) :
    chordEquations E X Y U V R S := by
  have dx := short_sub_germ hx hu
  have dy := short_sub_germ hy hv
  have e := (((hr.add (SigmaGermValue.const z E.a₂)).add hx).add hu).mul (dx.mul dx)
  have f := (dy.mul dy).add (((SigmaGermValue.const z E.a₁).mul dy).mul dx)
  have g := (((hs.add hy).add ((SigmaGermValue.const z E.a₁).mul hr)).add
    (SigmaGermValue.const z E.a₃)).mul dx
  have k := dy.mul (short_sub_germ hx hr)
  simp only [chordEquations,WeierstrassCurve.map,pow_two] at ch ⊢
  rw [ch.1] at e
  rw [ch.2] at g
  exact ⟨e.unique f hz,g.unique k hz⟩

private theorem short_chart_chord {E : WeierstrassCurve K} {v : PowerSeries K}
    (d : SigmaFormalChart E v) {a b c : K} {P Q R : E.toAffine.Point}
    (hp : d.atPoint a P) (hq : d.atPoint b Q) (hr : d.atPoint c R)
    (ne : P ≠ Q)
    (ch : chordEquations E (affineCoords E.toAffine P false) (affineCoords E.toAffine P true)
        (affineCoords E.toAffine Q false) (affineCoords E.toAffine Q true)
        (affineCoords E.toAffine R false) (affineCoords E.toAffine R true)) :
    P + Q = R := by
  obtain ⟨a₁,b₁,_,_,_,h₁,rfl⟩ := hp
  obtain ⟨a₂,b₂,_,_,_,h₂,rfl⟩ := hq
  obtain ⟨a₃,b₃,_,_,_,h₃,rfl⟩ := hr
  have e : chordEquations E (a₁/b₁) (-1/b₁) (a₂/b₂) (-1/b₂) (a₃/b₃) (-1/b₃) := ch
  refine (chord_add_iff h₁ h₂ h₃ ?_).mpr e
  intro eq
  have t := e.1
  rw [eq,sub_self,zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero,mul_zero,add_zero] at t
  have ey := sub_eq_zero.mp (eq_zero_of_pow_eq_zero t.symm)
  apply ne
  rw [Point.some.injEq]
  exact ⟨eq,ey⟩

/- Evaluate the three scaled rays at one, after choosing one neighbourhood
for the original Laurent coordinates and the injective chart. -/
set_option maxHeartbeats 2000000 in
theorem short_ray_add (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] [IsAlgClosed K]
    {E : WeierstrassCurve K} [E.IsElliptic] {v : PowerSeries K}
    (h1 : E.a₁ = 0) (h3 : E.a₃ = 0) (d : SigmaFormalChart E v) :
    ∀ᶠ z : K × K in 𝓝 0, z.1 ≠ 0 → z.2 ≠ 0 → z.1 ≠ z.2 → z.1 + z.2 ≠ 0 →
      d.germPoint (z.1 + z.2) = d.germPoint z.1 + d.germPoint z.2 := by
  have point := d.germPoint_eventually p h1 h3
  obtain ⟨s,hs,inj⟩ := d.local_injective p d.germPoint d.germPoint_zero point
  obtain ⟨ox,oy,_,hx,ht,_⟩ := sigmaCanonical_spec h1 h3 d
  have germ := sigma_germ_origin p E d _ _ ox oy hx ht
  have near : ∀ᶠ x : K in 𝓝 0, x ∈ s ∧ ∀ hx : x ≠ 0,
      d.atPoint x (d.germPoint x) ∧
      SigmaGermValue (cmRayX h1 h3 d (Units.mk0 x hx)) 1
        (affineCoords E.toAffine (d.germPoint x) false) ∧
      SigmaGermValue (cmRayY h1 h3 d (Units.mk0 x hx)) 1
        (affineCoords E.toAffine (d.germPoint x) true) := by
    filter_upwards [hs,point,germ] with x xs px gx
    refine ⟨xs,fun hn => ?_⟩
    obtain ⟨xx,yy⟩ := gx hn _ (px hn)
    refine ⟨px hn,?_,?_⟩
    · unfold cmRayX
      apply SigmaGermValue.scale
      rw [mul_one]
      exact xx
    · unfold cmRayY
      apply SigmaGermValue.scale
      rw [mul_one]
      exact yy
  have ta : Tendsto (fun z : K × K => z.1) (𝓝 0) (𝓝 0) := continuous_fst.tendsto _
  have tb : Tendsto (fun z : K × K => z.2) (𝓝 0) (𝓝 0) := continuous_snd.tendsto _
  have tc : Tendsto (fun z : K × K => z.1 + z.2) (𝓝 0) (𝓝 0) := by
    simpa using ta.add tb
  filter_upwards [ta.eventually near,tb.eventually near,tc.eventually near] with z ha hb hc
  intro na nb ne nc
  obtain ⟨pa,xa,ya⟩ := ha.2 na
  obtain ⟨pb,xb,yb⟩ := hb.2 nb
  obtain ⟨pc,xc,yc⟩ := hc.2 nc
  have ch := (sigma_ray_add h1 h3 d (Units.mk0 z.1 na) (Units.mk0 z.2 nb) ne nc).2
  exact (short_chart_chord d pa pb pc (fun e => ne (inj ha.1 hb.1 e))
    (short_eval_chord E (one_ne_zero : (1 : K) ≠ 0) xa ya xb yb xc yc ch)).symm

#print axioms short_ray_add
end Q484.Signed
