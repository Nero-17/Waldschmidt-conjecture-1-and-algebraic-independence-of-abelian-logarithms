import Q484.HeightFull.ReceiveEmbedding
import Q484.Division.Receive
namespace Q484.HeightDisk
open Cardinal NumberField IsDedekindDomain Q484.Division
open scoped Cardinal

theorem receiveDenseSize {F L : Type} [Countable F] [MetricSpace L]
    (g : F → L) (dense : DenseRange g) : #L ≤ #ℂ := by
  let f := fun x : L => fun y : F => dist (g y) x
  have inj : Function.Injective f := by
    intro x y h
    have eq : (fun z : L => dist z x) = (fun z : L => dist z y) :=
      dense.equalizer (by fun_prop) (by fun_prop) h
    exact dist_eq_zero.mp ((congrFun eq x).symm.trans (dist_self x))
  refine (mk_le_of_injective inj).trans ?_
  rw [mk_arrow,mk_real,mk_complex,lift_id,lift_id]
  exact (power_le_power_left ((lt_of_le_of_lt zero_le aleph0_lt_continuum).ne') (mk_le_aleph0 (α := F))).trans
    continuum_power_aleph0.le

variable {Base : Type} [Field Base] [NumberField Base]
    (F : Type) [Field F] [NumberField F] [Algebra Base F]
    (p : ℕ) [hp : Fact p.Prime]
    (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [hw : place.LiesOver (Ideal.span {(p : ℤ)})]
    (v : ↥(primesOverFinset place (𝓞 F)))

theorem receiveFieldEmbedding (j : F →+* ℂ) :
    ∃ i : receiveField F p place v →+* ℂ, i.comp (algebraMap F (receiveField F p place v)) = j := by
  letI : Countable F := Countable.of_injective (Module.finBasis ℚ F).equivFun (Module.finBasis ℚ F).equivFun.injective
  exact receiveEmbedding j _ (receiveDenseSize _ (receive_dense F p place v))
#print axioms receiveFieldEmbedding
end Q484.HeightDisk
