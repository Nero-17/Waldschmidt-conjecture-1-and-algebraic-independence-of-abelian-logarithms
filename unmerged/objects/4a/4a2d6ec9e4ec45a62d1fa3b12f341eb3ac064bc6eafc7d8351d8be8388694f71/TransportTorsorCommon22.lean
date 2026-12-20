import Q484.CrystalFull.TransportTorsorCorrection22
import Q484.CrystalFull.TransportTorsorAtlasU22
namespace Q484.CrystalFull
open Q484.Crystal KaehlerDifferential
universe u
set_option maxHeartbeats 3200000

theorem torsorCommon22 {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    {N : ℕ} {pos : 0 < N} {hs : (N : S) = 0} {ht : (N : T) = 0}
    {K : Ideal S} {d : DividedPowers K} {M : Ideal T} {e : DividedPowers M}
    {L J : Type u} {E : PrimitiveSystem R (pdAffineIntersection W) S L}
    {P : PrimitiveSystem R (pdAffineIntersection W) T J}
    (H : TraceChartSystem E K d pos hs) (G : TraceChartSystem P M e pos ht)
    (ρ : S →ₐ[R] T) (hρ : d.IsDPMorphism e ρ.toRingHom)
    (i j : L) (k l : J) (same : ∀ x, ρ (E.f j x) - P.f k x ∈ M) :
    ∃ A : TracePathAtlas R T (pdAffineIntersection W) M N (ULift.{u} (Fin 4)),
      A.f ⟨0⟩ = ρ.comp (E.f i) ∧ A.f ⟨1⟩ = ρ.comp (E.f j) ∧
      A.f ⟨2⟩ = P.f k ∧ A.f ⟨3⟩ = P.f l ∧
      ∀ v : R × R, let z := ((traceTransportBasis W).vector v).val
                   let η := KaehlerDifferential.map R R W.CoordinateRing (pdAffineIntersection W) z.1.1
                   let ω := KaehlerDifferential.map R R (pdInfinityRing W) (pdAffineIntersection W) z.1.2;
                   -torsorMixed21 W P v (false,k) (true,l) - ρ (-torsorMixed21 W E v (false,i) (true,j)) =
                     A.integral e pos ht ⟨0⟩ ⟨2⟩ η - A.integral e pos ht ⟨1⟩ ⟨3⟩ ω := by
  have hij (x : pdAffineIntersection W) : ρ.comp (E.f i) x - ρ.comp (E.f j) x ∈ M := by
    have diff : E.f i x - E.f j x ∈ K := by
      rw [H.ef,← H.atlas.target j i,← H.atlas.target j j]
      exact trace_path_eval_diff _ _ (H.atlas.zero j) (H.atlas.mem j i) _
    rw [AlgHom.comp_apply,AlgHom.comp_apply,← map_sub]
    exact hρ.ideal_comp (Ideal.mem_map_of_mem _ diff)
  have hkl (x : pdAffineIntersection W) : P.f k x - P.f l x ∈ M := by
    rw [G.ef,← G.atlas.target l k,← G.atlas.target l l]
    exact trace_path_eval_diff _ _ (G.atlas.zero l) (G.atlas.mem l k) _
  obtain ⟨A,a,b,c,f⟩ := torsorAtlasU22 W e pos ht _ _ _ _ hij same hkl
  refine ⟨A,a,b,c,f,?_⟩
  intro v z η ω
  have hid : e.IsDPMorphism e (AlgHom.id R T).toRingHom :=
    ⟨Ideal.map_le_iff_le_comap.mpr (fun _ hx => hx),fun {_} _ _ => rfl⟩
  have h := torsorEdgeApply22 W A G (AlgHom.id R T) hid k l ⟨2⟩ ⟨3⟩ c.symm f.symm v ht
  rw [AlgHom.id_apply] at h
  rw [h,torsorEdgeApply22 W A H ρ hρ i j ⟨0⟩ ⟨1⟩ a.symm b.symm v ht]
  exact torsorEdgeCorrection22 W pos ht e A ⟨0⟩ ⟨1⟩ ⟨2⟩ ⟨3⟩ v
#print axioms torsorCommon22
end Q484.CrystalFull
