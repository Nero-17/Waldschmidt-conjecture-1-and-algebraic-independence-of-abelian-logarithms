import Q484.CrystalFull.TransportGenericSquare
import Q484.Crystal.TraceTransportRealized
import Q484.Crystal.TraceTransportTruncEval
namespace Q484.Crystal
open Polynomial KaehlerDifferential
universe u
variable {R B C T U V S : Type u} [CommRing R] [CommRing B] [CommRing C] [CommRing T]
  [CommRing U] [CommRing V] [CommRing S] [Algebra R B] [Algebra R C] [Algebra R T]
  [Algebra R U] [Algebra R V] [Algebra R S]
  [Algebra B T] [Algebra C T] [IsScalarTower R B T] [IsScalarTower R C T]
  [Algebra U S] [Algebra V S] [IsScalarTower R U S] [IsScalarTower R V S]
noncomputable section
def transportPureSystem (f : B →ₐ[R] U) : PrimitiveSystem R B U PUnit.{u+1} where
  f _ := f
  pull _ := pdPull f
  integral _ _ := 0
  pull_D _ := pdPull_D f
  dI _ _ w := by simp
  Id _ _ x := by simp
  triangle _ _ _ w := by simp

def transportPureAtlas (f : B →ₐ[R] U) (I : Ideal U) {N : ℕ} (pos : 0 < N) :
    TracePathAtlas R U B I N PUnit.{u+1} where
  f _ := f
  path _ := (IsScalarTower.toAlgHom R U (AdjoinRoot (X^N : U[X]))).comp f
  ev _ _ := traceTruncEval N 0 (zero_pow pos.ne')
  mem _ _ := by rw [trace_trunc_eval_root]; exact I.zero_mem
  zero _ := trace_trunc_eval_root _ _ _
  target _ _ x := (traceTruncEval N (0:U) (zero_pow pos.ne')).commutes (f x)
  shift _ _ := AlgHom.id _ _
  change _ _ := rfl
  coord _ _ _ := rfl

theorem transport_pure_pull (f : B →ₐ[R] U) (h : T →ₐ[R] S)
    (hf : ∀ x, h (algebraMap B T x) = algebraMap U S (f x)) (w : Ω[B⁄R]) :
    pdPull h (KaehlerDifferential.map R R B T w) =
      KaehlerDifferential.map R R U S (pdPull f w) := by
  rw [← transport_pd_tower,← transport_pd_tower,transport_pd_comp,transport_pd_comp]
  exact congrArg (fun v : B →ₐ[R] S => pdPull v w) (AlgHom.ext hf)

def transportPureCover (f : B →ₐ[R] U) (g : C →ₐ[R] V) (h : T →ₐ[R] S)
    (hf : ∀ x, h (algebraMap B T x) = algebraMap U S (f x))
    (hg : ∀ x, h (algebraMap C T x) = algebraMap V S (g x)) :
    PrimitiveCover R B C T U V S PUnit.{u+1} PUnit.{u+1} PUnit.{u+1} where
  left := transportPureSystem f
  right := transportPureSystem g
  both := transportPureSystem h
  l := id
  r := id
  lf _ := hf
  rf _ := hg
  lp _ := transport_pure_pull f h hf
  rp _ := transport_pure_pull g h hg
  li _ _ _ := (map_zero _).symm
  ri _ _ _ := (map_zero _).symm

theorem transport_pure_realized (f : B →ₐ[R] U) (g : C →ₐ[R] V) (h : T →ₐ[R] S)
    (hf : ∀ x, h (algebraMap B T x) = algebraMap U S (f x))
    (hg : ∀ x, h (algebraMap C T x) = algebraMap V S (g x))
    {I : Ideal R} {J : Ideal S} (d : DividedPowers I) (e : DividedPowers J)
    {N : ℕ} (pos : 0 < N) (hn : (N:S) = 0)
    (base : J = I.map (algebraMap R S)) (pd : d.IsDPMorphism e (algebraMap R S)) :
    (transportPureCover f g h hf hg).realized d N := by
  refine ⟨fun _ x y => (pdPull_smul f x _).trans (by rw [pdPull_D]; rfl),
    fun _ x y => (pdPull_smul g x _).trans (by rw [pdPull_D]; rfl),
    J,e,pos,hn,base,pd,⟨transportPureAtlas h J pos,rfl,?_,?_⟩⟩
  · funext i j
    have t := (transportPureAtlas h J pos).integral_triangle e pos hn i i i
    exact (add_left_cancel ((add_zero _).trans t)).symm.symm
  · intro i x y
    exact (pdPull_smul h x _).trans (by rw [pdPull_D]; rfl)
end
end Q484.Crystal
