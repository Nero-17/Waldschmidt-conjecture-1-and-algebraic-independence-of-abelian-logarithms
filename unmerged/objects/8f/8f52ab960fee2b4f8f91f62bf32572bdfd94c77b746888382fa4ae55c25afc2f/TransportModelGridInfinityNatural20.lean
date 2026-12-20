import Q484.Crystal.TraceTransportInfinitySquare
import Q484.Crystal.TraceTransportInfinitySmooth
import Q484.Crystal.TraceTransportPathUniqueU
import Q484.Crystal.TraceTransportPathScalarLocal
import Q484.Crystal.TraceTransportAtlasCover

namespace Q484.CrystalFull
open Q484.Crystal Polynomial KaehlerDifferential WeierstrassCurve
universe u
set_option maxHeartbeats 4600000
set_option backward.isDefEq.respectTransparency true

section
variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {N : ℕ} {I : Ideal A}
local notation "T" => AdjoinRoot (X^N : A[X])
local notation "ι" => algebraMap A T
local notation "S" => AdjoinRoot.root (X^N : A[X])

set_option maxHeartbeats 1600000 in
theorem tracePathInfinityCommon20 (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    (h : DividedPowers I) (pos : 0 < N) (hN : (N : A) = 0)
    (f g : pdInfinityRing W →ₐ[R] T) (s t u v : T →ₐ[A] A)
    (hs : s S = 0) (ht : t S ∈ I) (hu : u S = 0) (hv : v S ∈ I)
    (start : ∀ z, s (f z) = u (g z)) (finish : ∀ z, t (f z) = v (g z)) :
    ∃ (path : pdInfinityRing W →ₐ[R] T) (σ τ : T →ₐ[A] T),
      (σ.restrictScalars R).comp path = f ∧ (τ.restrictScalars R).comp path = g ∧
      s (σ S) = 0 ∧ u (τ S) = 0 ∧ t (σ S) ∈ I ∧ t (σ S) = v (τ S) := by
  let X₀ := AdjoinRoot.of (pdInfinityPolynomial W) X
  let Z₀ := AdjoinRoot.root (pdInfinityPolynomial W)
  let x := s (f X₀)
  let z := s (f Z₀)
  have base : pdInfinityEq W x z = 0 := trace_infinity_image W ((s.restrictScalars R).comp f)
  have cop : IsCoprime (pdInfinityFx W x z) (pdInfinityFz W x z) := by
    have hi : pdInfinityEq (W.map (algebraMap R A)) x z = 0 := by
      simpa only [pdInfinityEq,Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,
        Algebra.algebraMap_self_apply] using base
    simpa only [pdInfinityFx,pdInfinityFz,Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,
      Algebra.algebraMap_self_apply] using trace_transport_inf_smooth (W.map (algebraMap R A)) _ _ hi
  obtain ⟨a,b,bez⟩ := cop
  obtain ⟨P,_,_,hm,hc⟩ := trace_transport_infinity_atlas W h pos hN
    (fun _ : Unit => x) (fun _ => z) (fun _ => a) (fun _ => b)
    (fun _ _ => by rw [sub_self]; exact I.zero_mem)
    (fun _ _ => by rw [sub_self]; exact I.zero_mem) (fun _ => base) (fun _ => bez)
  have change (q : pdInfinityRing W →ₐ[R] T) (e : T →ₐ[A] A) (he : e S = 0)
      (hx : e (q X₀) = x) (hz : e (q Z₀) = z) :
      ∃ σ : T →ₐ[A] T, (σ.restrictScalars R).comp (P.path ()) = q ∧
        σ S = ι b*(q X₀-ι x)-ι a*(q Z₀-ι z) ∧ σ S ∈ Ideal.span {S} ∧ e (σ S) = 0 := by
    have mx := trace_transport_path_diff e he (q X₀)
    have mz := trace_transport_path_diff e he (q Z₀)
    rw [hx] at mx
    rw [hz] at mz
    obtain ⟨σ,eq⟩ := trace_infinity_change W h hN x z a b base bez (P.path ()) q
      (hm ()) ⟨mx,mz⟩ (hc ())
    have root : σ S = ι b*(q X₀-ι x)-ι a*(q Z₀-ι z) := by
      rw [eq]
      simpa only [X₀,Z₀,AlgHom.comp_apply,AlgHom.restrictScalars_apply,map_sub,map_mul,AlgHom.commutes]
        using (congrArg σ (hc ())).symm
    refine ⟨σ,eq.symm,root,?_,?_⟩
    · rw [root]
      exact (Ideal.span {S}).sub_mem ((Ideal.span {S}).mul_mem_left _ mx) ((Ideal.span {S}).mul_mem_left _ mz)
    · rw [root]
      simp only [map_sub,map_mul,AlgHom.commutes,Algebra.algebraMap_self_apply,hx,hz,sub_self,mul_zero]
  obtain ⟨σ,hσ,eσ,mσ,zσ⟩ := change f s hs rfl rfl
  obtain ⟨τ,hτ,eτ,_,zτ⟩ := change g u hu (start X₀).symm (start Z₀).symm
  refine ⟨P.path (),σ,τ,hσ,hτ,zσ,zτ,trace_transport_path_mem t ht _ mσ,?_⟩
  rw [eσ,eτ]
  simp only [map_sub,map_mul,AlgHom.commutes,finish]

theorem tracePathInfinityUnique20 (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    (h : DividedPowers I) (pos : 0 < N) (hN : (N : A) = 0)
    (f g : pdInfinityRing W →ₐ[R] T) (s t u v : T →ₐ[A] A)
    (hs : s S = 0) (ht : t S ∈ I) (hu : u S = 0) (hv : v S ∈ I)
    (start : ∀ z, s (f z) = u (g z)) (finish : ∀ z, t (f z) = v (g z)) :
    tracePathIntegral h pos hN f 0 (t S) = tracePathIntegral h pos hN g 0 (v S) := by
  obtain ⟨path,σ,τ,hσ,hτ,zσ,zτ,m,e⟩ :=
    tracePathInfinityCommon20 W h pos hN f g s t u v hs ht hu hv start finish
  have left := trace_path_integral_change h pos hN path s t σ
    (by rw [hs]; exact I.zero_mem) ht (by rw [zσ]; exact I.zero_mem) m
  have right := trace_path_integral_change h pos hN path u v τ
    (by rw [hu]; exact I.zero_mem) hv (by rw [zτ]; exact I.zero_mem) (by rw [← e]; exact m)
  rw [hσ,hs,zσ,e] at left
  rw [hτ,hu,zτ] at right
  exact left.trans right.symm

end

theorem pdModelGridInfinityNatural20 {R U V : Type u} [CommRing R] [CommRing U]
    [CommRing V] [Algebra R U] [Algebra R V]
    (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    {I : Ideal U} {J : Ideal V} {h : DividedPowers I} {d : DividedPowers J}
    (F : U →ₐ[R] V) (hF : h.IsDPMorphism d F.toRingHom)
    {N : ℕ} {pos : 0 < N} {hu : (N : U) = 0} {hv : (N : V) = 0}
    {L M : Type u} {E : PrimitiveSystem R (pdInfinityRing W) U L}
    {G : PrimitiveSystem R (pdInfinityRing W) V M}
    (P : TraceChartSystem E I h pos hu) (Q : TraceChartSystem G J d pos hv)
    (i j : L) (k m : M)
    (hi : F.comp (E.f i) = G.f k) (hj : F.comp (E.f j) = G.f m)
    (ω : KaehlerDifferential R (pdInfinityRing W)) :
    F (E.integral i j ω) = G.integral k m ω := by
  rw [P.ef,Q.ef] at hi hj
  obtain ⟨s,hs,es⟩ := trace_path_scalar_eval F (P.atlas.ev i i)
  obtain ⟨t,ht,et⟩ := trace_path_scalar_eval F (P.atlas.ev i j)
  have hz : s (AdjoinRoot.root _) = 0 := by rw [hs,P.atlas.zero,map_zero]
  have hm : t (AdjoinRoot.root _) ∈ J := by
    rw [ht]
    exact hF.1 (Ideal.mem_map_of_mem _ (P.atlas.mem i j))
  have eq := tracePathInfinityUnique20 W d pos hv ((traceTruncBase N F).comp (P.atlas.path i))
    (Q.atlas.path k) s t (Q.atlas.ev k k) (Q.atlas.ev k m) hz hm (Q.atlas.zero k) (Q.atlas.mem k m)
    (fun x => by rw [AlgHom.comp_apply,es,P.atlas.target,Q.atlas.target]; exact DFunLike.congr_fun hi x)
    (fun x => by rw [AlgHom.comp_apply,et,P.atlas.target,Q.atlas.target]; exact DFunLike.congr_fun hj x)
  rw [P.ei,Q.ei]
  unfold TracePathAtlas.integral
  rw [trace_path_integral_base h d pos hu hv F (traceTruncBase N F) hF
    (trace_trunc_base_c N F) (trace_trunc_base_x N F) I.zero_mem (P.atlas.mem i j)
    (P.atlas.path i) ω,map_zero,← ht,eq]
#print axioms pdModelGridInfinityNatural20
end Q484.CrystalFull

