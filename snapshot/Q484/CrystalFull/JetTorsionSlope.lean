import Q484.Crystal.TraceSlopeSection
import Q484.Crystal.TraceSlopeZeta
import Q484.Crystal.TraceSlopeBound

namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing

theorem jet_short_slope {K : Type*} [Field K] [CharZero K]
    (E : WeierstrassCurve.Affine K) (x y u v : K) (hx : x ≠ u) :
    ((2*y + E.a₁*x + E.a₃) - (2*v + E.a₁*u + E.a₃)) /
      (2*((x+E.b₂/12)-(u+E.b₂/12))) = (y-v)/(x-u) + E.a₁/2 := by
  rw [add_sub_add_right_eq_sub,add_sub_add_right_eq_sub]
  field_simp [sub_ne_zero.mpr hx]
  <;> ring

variable {G A R : Type*} [AddCommGroup G] [CommRing A] [CommRing R]

/-- The shift is kept in the ambient ring, so it need not be integral at two. -/
theorem jet_torsion_slope (i : A →+* R) (N : ℕ) (unit : IsUnit (N : A))
    (b : G → R) (S T : G) (hT : N • T = 0) (shift : R) (s : ℕ → A)
    (step : ∀ j < N, b (S+(j+1) • T) = b (S+j • T) + b T - i (s j) - shift) :
    (N : R) * (b T - shift) = i (∑ j ∈ Finset.range N, s j) ∧
      ∃ d : A, i d = b T - shift := by
  have eq : (N : R) * (b T - shift) = i (∑ j ∈ Finset.range N, s j) := by
    rw [← nsmul_eq_mul,map_sum]
    apply trace_slope_telescope_nsmul (fun P => b P - shift) S T N (fun j => i (s j)) hT
    intro j hj
    rw [step j hj]
    ring
  refine ⟨eq, (↑(unit.unit⁻¹) : A) * ∑ j ∈ Finset.range N, s j, ?_⟩
  rw [map_mul,← eq,← mul_assoc,← map_natCast i N,← map_mul,
    show (↑(unit.unit⁻¹) : A) * (N : A) = 1 from unit.unit.inv_val,map_one,one_mul]

theorem jet_torsion_slope_coeff {K : Type*} [NormedField K] [CharZero K]
    (i : A →+* K) (hi : ∀ a, ‖i a‖ ≤ 1)
    (N : ℕ) (unit : IsUnit (N : PowerSeries A))
    (b : G → PowerSeries K) (S T : G) (hT : N • T = 0)
    (a₁ : PowerSeries A) (shift : PowerSeries K) (hs : 2 * shift = a₁.map i)
    (s : ℕ → PowerSeries A)
    (step : ∀ j < N, b (S+(j+1) • T) = b (S+j • T) + b T - (s j).map i - shift) :
    (∃ d : PowerSeries A, d.map i = b T - shift) ∧
      ∀ n : ℕ, ‖(b T).coeff n‖ ≤ ‖(2 : K)⁻¹‖ := by
  obtain ⟨d,hd⟩ := (jet_torsion_slope (PowerSeries.map i) N unit b S T hT shift s step).2
  refine ⟨⟨d,hd⟩, fun n => trace_slope_scaled_coeff i hi 2 (by decide) (b T) ?_ n⟩
  refine ⟨2*d+a₁,?_⟩
  rw [map_add,map_mul,map_ofNat,hd,← hs]
  norm_num
  <;> ring

/-- Auxiliary torsion of coprime order replaces a cardinality hypothesis on E[N]. -/
theorem jet_torsion_coprime_integral [IsLocalRing A] {K : Type*} [Field K] [CharZero K]
    [DecidableEq (ResidueField A)] (i : A →+* K)
    (W : WeierstrassCurve.Affine (ResidueField A)) [W.IsElliptic]
    (E : WeierstrassCurve.Affine K) (N l : ℕ) (unit : IsUnit (N : A))
    (S T : W.Point) (hT : N • T = 0) (hS : l • S = 0) (nt : T ≠ 0) (ns : S ≠ 0)
    (cop : N.Coprime l) (x y : W.Point → A) (b : W.Point → K)
    (redT : residue A (x T) = affineCoords W T false)
    (red : ∀ j < N, residue A (x (S+j • T)) = affineCoords W (S+j • T) false)
    (rep : ∀ j < N, let P := S+j • T
      TraceSlopeRep E (i (x P)) (i (y P)) (i (x T)) (i (y T))
        (b P - E.a₁/2) (b T - E.a₁/2) (b (P+T) - E.a₁/2)) :
    ∃ d : A, i d = b T - E.a₁/2 := by
  have avoid := trace_slope_orbit hT hS ns cop
  have sep (j : ℕ) (hj : j < N) : residue A (x (S+j • T)) ≠ residue A (x T) := by
    obtain ⟨ne,ht,hn,_⟩ := avoid j
    rw [red _ hj,redT]
    exact (trace_slope_coordinate W T _ nt ne ht hn).symm
  apply trace_slope_integral i N unit (x T) (y T)
    (fun j => x (S+j • T)) (fun j => y (S+j • T)) (fun j hj => sep j (Finset.mem_range.mp hj))
  apply trace_slope_telescope (fun P => b P - E.a₁/2) S T N _ hT
  intro j hj
  have hu : IsUnit (x (S+j • T) - x T) := (residue_ne_zero_iff_isUnit _).mp
    (by rw [map_sub]; exact sub_ne_zero.mpr (sep j hj))
  have hx := (hu.map i).ne_zero
  rw [map_sub,sub_ne_zero] at hx
  rw [add_nsmul,one_nsmul,← add_assoc]
  exact trace_slope_zeta_pair E _ _ _ _ _ _ _ hx (rep j hj)

end Q484.CrystalFull
