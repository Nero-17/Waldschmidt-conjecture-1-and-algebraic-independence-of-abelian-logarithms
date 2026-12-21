import Q484.JointCrystal.Entry75JinLogPoint
import Q484.HeightFull.HJetComplexCubic

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.AddSection
open Q484.Projection.ProjectiveChart Q484.HeightGrid Q484.Height Q484.JointCrystal
open scoped CategoryTheory.MonObj Classical
open Filter Topology WeierstrassCurve.Affine
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency true
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {A : AbelianVariety K} {E : VectorExtension A}
    {e : A.variety.left ⟶ space (Fin 3) K} [IsClosedImmersion e]
    {s : ∀ i, standardObject A e i ⟶ E.total} {c g₂ : K}
    (data : MarkedArchClassical E e s c g₂)

theorem rankArchLatticeY (Λ : PeriodPair) (ex : data.X = Λ.weierstrassP)
    (z : ℂ) (hz : data.S z ≠ 0) : data.Y z = Λ.derivWeierstrassP z := by
  have hd := (data.disc.dx z trivial hz).deriv
  rw [ex,PeriodPair.deriv_weierstrassP] at hd
  exact hd.symm

noncomputable def rankArchLatticeModel (Λ : PeriodPair) (ex : data.X = Λ.weierstrassP) :
    MarkedArchClassical E e s c g₂ := by
  have near (z : ℂ) (hz : data.S z ≠ 0) : data.Y =ᶠ[𝓝 z] Λ.derivWeierstrassP :=
    ((data.disc.ds z trivial hz).continuousAt.eventually_ne hz).mono (rankArchLatticeY data Λ ex)
  refine { data with Y := Λ.derivWeierstrassP, disc := ?_, ode := ?_, chart := ?_ }
  · refine { data.disc with dx := ?_, dy := ?_ }
    · intro z h hz
      rw [← rankArchLatticeY data Λ ex z hz]
      exact data.disc.dx z h hz
    · intro z h hz
      exact (data.disc.dy z h hz).congr_of_eventuallyEq (near z hz).symm
  · intro z hz
    rw [← (near z hz).deriv_eq]
    exact data.ode z hz
  · intro z hz
    rw [← rankArchLatticeY data Λ ex z (mt (data.hz z).mp hz)]
    exact data.chart z hz

theorem rankArchGeneratedLattice (g₃ : K)
    (wp : data.X = FW.wp data.periods)
    (hζ : ∀ z, data.S z ≠ 0 → HasDerivAt data.ζ (-data.X z) z)
    (proj : ℂ → (markedShort (algebraMap K ℂ g₂) (algebraMap K ℂ g₃)).Point)
    (affine : ∀ z, data.S z ≠ 0 → ∃ h, proj z = .some (data.X z) (data.Y z/2) h) :
    ∃ Λ : PeriodPair, data.X = Λ.weierstrassP ∧
      (∀ w ∈ Λ.lattice, data.S w = 0) ∧
      (∀ w, data.S w ≠ 0 → HasDerivAt data.ζ (-Λ.weierstrassP w) w) ∧
      algebraMap K ℂ g₂ = Λ.g₂ ∧ algebraMap K ℂ g₃ = Λ.g₃ := by
  let Λ := jinLogPeriods data.periods
  have ex : data.X = Λ.weierstrassP := wp.trans (jinLogPeriods_wp _).symm
  have zero (z : ℂ) (hz : z ∈ Λ.lattice) : data.S z = 0 := by
    obtain ⟨m,n,he⟩ := Λ.mem_lattice.mp hz
    apply (data.hz z).mpr
    apply (data.exactness z).mpr
    refine ⟨(m,n),?_⟩
    rw [data.eq]
    exact he
  have curve (w : ℂ) (hw : data.S w ≠ 0) :
      data.Y w ^ 2 = 4 * data.X w ^ 3 - Λ.g₂ * data.X w - Λ.g₃ := by
    rw [rankArchLatticeY data Λ ex w hw,ex]
    exact Λ.derivWeierstrassP_sq w (fun h => hw (zero w h))
  obtain ⟨w,hw⟩ : ∃ w, data.S w ≠ 0 := by
    by_contra! he
    have hz : data.S = fun _ => 0 := funext he
    have hd := data.disc.one.deriv
    rw [hz,deriv_const'] at hd
    exact zero_ne_one hd
  have hg : algebraMap K ℂ g₂ = Λ.g₂ := by
    have hd := (data.disc.dy_cubic data.h.simple curve hw).deriv
    rw [data.ode w hw] at hd
    linear_combination -2 * hd
  refine ⟨Λ,ex,zero,fun z hz => by rw [← ex]; exact hζ z hz,hg,?_⟩
  obtain ⟨h,_⟩ := affine w hw
  have hh := (equation_iff _ _).mp h.1
  simp only [markedShort,hg] at hh
  linear_combination 4 * hh - curve w hw

#print axioms rankArchLatticeModel
#print axioms rankArchGeneratedLattice
end Q484.HeightFull
