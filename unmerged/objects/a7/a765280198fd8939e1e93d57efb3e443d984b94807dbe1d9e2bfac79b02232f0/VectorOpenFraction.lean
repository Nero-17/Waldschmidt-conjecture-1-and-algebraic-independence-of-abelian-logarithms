import Q484.HeightFull.VectorOpenSquare
import Q484.Geometry.BasicDenominator
import Q484.Main.EvalNonzero
import Q484.AddSection.Eval
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.Main Filter Topology
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
variable {K : Type} [Field K] [Algebra K ℂ] (A : AbelianVariety K)
    (U V : A.variety.left.Opens)
local notation "Pt" => Over.mk (fieldSpecMap K ℂ)

theorem vectorOpenFractionEval (y : Pt ⟶ vectorOpen A U) (f : Γ((vectorOpen A U).left,⊤)) :
    ev y f = ambientEval U (y ≫ vectorOpenMap A U)
      (show (y ≫ vectorOpenMap A U).left (⊥ : PrimeSpectrum ℂ) ∈ U from
        (show U.toScheme from y.left (⊥ : PrimeSpectrum ℂ)).property) (U.topIso.hom f) := by
  have hu : U.topIso.inv = U.ι.appLE U ⊤ U.ι_preimage_self.ge := by
    rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
    congr 1
  have he := Scheme.Hom.appLE_comp_appLE y.left U.ι U ⊤ ⊤ U.ι_preimage_self.ge le_rfl
  have ht : y.left.appLE ⊤ ⊤ le_rfl = y.left.appTop := Scheme.Hom.appLE_eq_app y.left (U := ⊤)
  rw [← hu,ht] at he
  have e := ConcreteCategory.congr_hom he (U.topIso.hom f)
  change y.left.appTop (U.topIso.inv (U.topIso.hom f)) = _ at e
  rw [show U.topIso.inv (U.topIso.hom f) = f from ConcreteCategory.congr_hom U.topIso.hom_inv_id f] at e
  exact congrArg (Scheme.ΓSpecIso (.of ℂ)).hom e

theorem vectorOpenFraction (hv : IsAffineOpen V)
    (p : A.variety.left) (hp : p ∈ U) (hp' : p ∈ V) (f : Γ((vectorOpen A U).left,⊤)) :
    ∃ (h a : Γ(A.variety.left,V)) (n : ℕ), p ∈ A.variety.left.basicOpen h ∧
      ∀ (y : Pt ⟶ vectorOpen A U) (hy : (y ≫ vectorOpenMap A U).left (⊥ : PrimeSpectrum ℂ) ∈ V),
        ambientEval V (y ≫ vectorOpenMap A U) hy h ≠ 0 →
        ev y f = ambientEval V (y ≫ vectorOpenMap A U) hy a /
          ambientEval V (y ≫ vectorOpenMap A U) hy h ^ n := by
  obtain ⟨h,le,hm⟩ := hv.exists_basicOpen_le (V := U) ⟨p,hp⟩ hp'
  obtain ⟨n,a,eq⟩ := basicDenominator hv h
    (A.variety.left.presheaf.map (homOfLE le).op (U.topIso.hom f))
  refine ⟨h,a,n,hm,?_⟩
  intro y hy hn
  let t := y ≫ vectorOpenMap A U
  have ht := (eval_nonzero t.left h hy).mp hn
  have e := congrArg (ambientEval _ t ht) eq
  rw [map_mul,map_pow] at e
  simp only [ambientEval_apply,eval_restrict] at e
  rw [vectorOpenFractionEval,eq_div_iff (pow_ne_zero n hn),mul_comm]
  exact e.symm

theorem vectorOpenFractionAnalytic (hv : IsAffineOpen V)
    (y : ℂ → (Pt ⟶ vectorOpen A U)) (x : ℂ)
    (mem : ∀ᶠ z in 𝓝 x, (y z ≫ vectorOpenMap A U).left (⊥ : PrimeSpectrum ℂ) ∈ V)
    (reg : ∀ a : Γ(A.variety.left,V), ∃ g : ℂ → ℂ, AnalyticAt ℂ g x ∧
      ∀ᶠ z in 𝓝 x, ∀ hz, ambientEval V (y z ≫ vectorOpenMap A U) hz a = g z) :
    ∀ f, AnalyticAt ℂ (fun z => ev (y z) f) x := by
  intro f
  have hu : (y x ≫ vectorOpenMap A U).left (⊥ : PrimeSpectrum ℂ) ∈ U :=
    (show U.toScheme from (y x).left (⊥ : PrimeSpectrum ℂ)).property
  obtain ⟨h,a,n,hm,eq⟩ := vectorOpenFraction A U V hv _ hu mem.self_of_nhds f
  obtain ⟨g,hg,eg⟩ := reg a
  obtain ⟨d,hd,ed⟩ := reg h
  have ne : d x ≠ 0 := by
    rw [← ed.self_of_nhds mem.self_of_nhds]
    exact (eval_nonzero _ h mem.self_of_nhds).mpr hm
  apply (hg.div (hd.pow n) (pow_ne_zero n ne)).congr
  filter_upwards [mem,eg,ed,hd.continuousAt.eventually_ne ne] with z hz ha hh hn
  have hne := (hh hz).trans_ne hn
  simp only [Pi.div_apply,Pi.pow_apply,eq (y z) hz hne,ha hz,hh hz]

#print axioms vectorOpenFractionAnalytic
end Q484.HeightFull
