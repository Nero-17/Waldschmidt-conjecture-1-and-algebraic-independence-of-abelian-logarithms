import Q484.CrystalFull.JetModelSecantAverage
namespace Q484.CrystalFull
open Q484.Crystal WeierstrassCurve.Affine
set_option maxHeartbeats 1400000
variable {K H : Type} [Field K] [DecidableEq K] [CharZero K]
  [AddCommGroup H] [Finite H] (W : WeierstrassCurve.Affine K) [W.IsElliptic]

theorem jetSec_descend (f : H →+ W.Point) :
    ∃ b : H → K, ∀ T U : H, f T ≠ 0 → f U ≠ 0 →
      affineCoords W (f T) false ≠ affineCoords W (f U) false →
      b T + b U - b (T+U) = jetSec W (f T) (f U) := by
  classical
  let L := AlgebraicClosure K
  let j := algebraMap K L
  let r := Point.map (W' := W) (Algebra.ofId K L)
  have ri : Function.Injective r := Point.map_injective (W' := W) (Algebra.ofId K L)
  let V : WeierstrassCurve.Affine L := W.map j
  letI : V.IsElliptic := by unfold V; infer_instance
  have xy (P : W.Point) (hp : P ≠ 0) (i : Bool) :
      affineCoords V (r P) i = j (affineCoords W P i) := by
    cases P with
    | zero => exact (hp rfl).elim
    | some x y h => cases i <;> rfl
  obtain ⟨b,hb⟩ := jetSec_average V (r.comp f)
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : L) ≠ 0)
  have ret (x : K) : φ (j x) = x := by
    rw [show j x = x • (1:L) by rw [Algebra.smul_def,mul_one],
      map_smul,hφ,smul_eq_mul,mul_one]
  refine ⟨fun i => φ (b i),?_⟩
  intro T U nt nu sep
  have nz (i : H) (hi : f i ≠ 0) : r (f i) ≠ 0 :=
    fun h => hi (ri (h.trans (map_zero r).symm))
  have e := hb T U (nz T nt) (nz U nu) (by
    change affineCoords V (r (f T)) false ≠ affineCoords V (r (f U)) false
    rw [xy _ nt,xy _ nu]
    exact j.injective.ne sep)
  have eq : jetSec V (r (f T)) (r (f U)) = j (jetSec W (f T) (f U)) := by
    simp only [jetSec,xy _ nt,xy _ nu,map_div₀,map_sub]
  rw [← map_add,← map_sub,e]
  exact (congrArg φ eq).trans (ret _)
end Q484.CrystalFull
