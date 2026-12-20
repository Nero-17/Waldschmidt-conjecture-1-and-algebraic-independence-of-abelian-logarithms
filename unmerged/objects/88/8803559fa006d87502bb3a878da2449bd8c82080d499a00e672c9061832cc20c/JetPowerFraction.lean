import Mathlib

namespace Q484.CrystalFull
open TrivSqZeroExt
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

/-- As in Q484.Curve.extend_field_derivation, lift the identity through dual
numbers. Here formal smoothness is supplied by localization alone. -/
theorem jet_fraction_extension {F K : Type*} [Field F] [CommRing K] [IsDomain K]
    [Algebra F K] (L : Type*) [Field L] [Algebra K L] [Algebra F L]
    [IsScalarTower F K L] [IsFractionRing K L] (D : Derivation F K K) :
    ∃ δ : Derivation F L L, ∀ x : K,
      δ (algebraMap K L x) = algebraMap K L (D x) := by
  let b : K →+* TrivSqZeroExt L L :=
    { toFun := fun x => ⟨algebraMap K L x, algebraMap K L (D x)⟩
      map_zero' := by ext <;> simp
      map_one' := by ext <;> simp [D.map_one_eq_zero]
      map_add' := by intro x y; ext <;> simp <;> rfl
      map_mul' := by
        intro x y
        apply TrivSqZeroExt.ext
        · exact map_mul (algebraMap K L) x y
        · change algebraMap K L (D (x*y)) =
            algebraMap K L x * algebraMap K L (D y) +
              algebraMap K L (D x) * algebraMap K L y
          rw [D.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,mul_comm (algebraMap K L y)] }
  letI : Algebra K (TrivSqZeroExt L L) := b.toAlgebra
  let p : TrivSqZeroExt L L →ₐ[K] L :=
    { (fstHom F L L).toRingHom with commutes' := fun _ => rfl }
  have hp : Function.Surjective p := fun x => ⟨⟨x,0⟩,rfl⟩
  have hnil : IsNilpotent (RingHom.ker p.toRingHom) := ⟨2,kerIdeal_sq L L⟩
  let _ : Algebra.FormallySmooth K L := .of_isLocalization (nonZeroDivisors K)
  let s := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id K L) p hp hnil
  have hs (x : L) : (s x).fst = x :=
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id K L) p hp hnil x
  have hd (x : K) : (s (algebraMap K L x)).snd = algebraMap K L (D x) :=
    congrArg (fun z : TrivSqZeroExt L L => z.snd) (s.commutes x)
  have hm (x y : L) : (s (x*y)).snd = x * (s y).snd + y * (s x).snd := by
    rw [map_mul,snd_mul,hs,hs]
    change x * (s y).snd + (s x).snd * y = _
    rw [mul_comm (s x).snd]
  let d : L →ₗ[F] L :=
    { toFun := fun x => (s x).snd
      map_add' := by intro x y; rw [map_add,snd_add]
      map_smul' := by
        intro c x
        change (s (c • x)).snd = c • (s x).snd
        rw [Algebra.smul_def,Algebra.smul_def,hm,IsScalarTower.algebraMap_apply F K L,
          hd,D.map_algebraMap,map_zero,mul_zero,add_zero] }
  exact ⟨Derivation.mk' d hm,hd⟩

end

noncomputable section
variable (F : Type*) [Field F]

def jetPowerFraction :
    Derivation F (FractionRing (PowerSeries F)) (FractionRing (PowerSeries F)) :=
  Classical.choose (jet_fraction_extension (FractionRing (PowerSeries F))
    (PowerSeries.derivative : Derivation F (PowerSeries F) (PowerSeries F)))

theorem jetPowerFraction_apply (f : PowerSeries F) :
    jetPowerFraction F (algebraMap (PowerSeries F) (FractionRing (PowerSeries F)) f) =
      algebraMap (PowerSeries F) (FractionRing (PowerSeries F)) (PowerSeries.derivative f) :=
  Classical.choose_spec (jet_fraction_extension (FractionRing (PowerSeries F))
    (PowerSeries.derivative : Derivation F (PowerSeries F) (PowerSeries F))) f

end
end Q484.CrystalFull
