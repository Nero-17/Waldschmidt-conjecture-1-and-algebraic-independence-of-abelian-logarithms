import Q484.CrystalFull.JetModelLayer
import Q484.Height.PeriodQuotient
import Q484.Height.ComplexTorsion
namespace Q484.CrystalFull
open Q484.Height
open scoped Classical in
theorem jetModelPeriodBound {F : Type} [Field F] [DecidableEq F]
    (E : WeierstrassCurve F) (periods : JetModelLayerPeriods E)
    {N : ℕ} (hn : 0 < N) :
    Finite (killedBy N E.toAffine.Point) ∧ Nat.card (killedBy N E.toAffine.Point) ≤ N^2 := by
  obtain ⟨j,p,e,ker,_,surj⟩ := periods
  letI : Algebra F ℂ := j.toAlgebra
  letI : NeZero N := ⟨hn.ne'⟩
  let Λ : ℤ × ℤ →+ ℂ :=
    { toFun := fun z => z.1 * p.ω₁ + z.2 * p.ω₂
      map_zero' := by simp
      map_add' := by intro x y; simp; ring }
  have hk (v : ℂ) : e v = 0 ↔ ∃ z, Λ z = v := by
    rw [ker,PeriodPair.mem_lattice]
    exact ⟨fun ⟨a,b,h⟩ => ⟨(a,b),h⟩,fun ⟨z,h⟩ => ⟨z.1,z.2,h⟩⟩
  let q := periodProjection e Λ hk N hn.ne'
  let f := fun z : ZMod N × ZMod N => q ((z.1.cast : ℤ),(z.2.cast : ℤ))
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨z,rfl⟩ := periodProjection_surjective e Λ surj hk N hn.ne' x
    refine ⟨(z.1,z.2),?_⟩
    change q (((z.1 : ZMod N).cast : ℤ), ((z.2 : ZMod N).cast : ℤ)) = q z
    rw [← sub_eq_zero,← map_sub]
    have dv (t : ℤ) : (N:ℤ) ∣ ((t : ZMod N).cast : ℤ) - t := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,ZMod.intCast_zmod_cast,sub_self]
    obtain ⟨a,ha⟩ := dv z.1
    obtain ⟨b,hb⟩ := dv z.2
    have eq : (((z.1 : ZMod N).cast : ℤ), ((z.2 : ZMod N).cast : ℤ)) - z = N • (a,b) :=
      Prod.ext (ha.trans (nsmul_eq_mul N a).symm) (hb.trans (nsmul_eq_mul N b).symm)
    rw [eq,map_nsmul]
    exact Subtype.ext (q (a,b)).property
  letI := Finite.of_surjective f hf
  let r := WeierstrassCurve.Affine.Point.map (W' := E.toAffine) (Algebra.ofId F ℂ)
  have inj : Function.Injective (torsionProjection N r) := fun _ _ h => Subtype.ext
    (WeierstrassCurve.Affine.Point.map_injective (W' := E.toAffine) (Algebra.ofId F ℂ)
      (congrArg Subtype.val h))
  letI : Finite (killedBy N (E.toAffine.baseChange ℂ).Point) := Finite.of_surjective f hf
  refine ⟨Finite.of_injective _ inj,(Nat.card_le_card_of_injective _ inj).trans ?_⟩
  change Nat.card (killedBy N (E.map j).toAffine.Point) ≤ N^2
  simpa [Nat.card_eq_fintype_card,ZMod.card,pow_two] using Nat.card_le_card_of_surjective f hf
end Q484.CrystalFull
