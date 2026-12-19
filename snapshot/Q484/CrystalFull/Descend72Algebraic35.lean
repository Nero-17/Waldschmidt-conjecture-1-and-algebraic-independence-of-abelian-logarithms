import Q484.CrystalFull.Descend72DenseResidue34
import Q484.CrystalFull.TransportIntegralResidue
namespace Q484.Crystal
open IsLocalRing Q484.CrystalFull

theorem descend72Algebraic35 (F : Type) [Field F] [CharZero F] [IsAlgClosed F]
    [Algebra.IsAlgebraic ℚ F] (p : ℕ) [Fact p.Prime] [Algebra F ℂ_[p]]
    [CharP (ResidueField (traceTransportBall ℂ_[p])) p]
    [Algebra (ZMod p) (ResidueField (traceTransportBall ℂ_[p]))] :
    Algebra.IsAlgebraic (ZMod p) (ResidueField (traceTransportBall ℂ_[p])) := by
  let O := transportIntegralPlace (algebraMap F ℂ_[p])
  let f : ResidueField O →+* ResidueField (traceTransportBall ℂ_[p]) :=
    ResidueField.map (transportIntegralEmbedding (algebraMap F ℂ_[p]))
  letI : CharP (ResidueField O) p := by
    constructor
    intro n
    rw [← f.injective.eq_iff, map_natCast, map_zero,
      CharP.cast_eq_zero_iff (ResidueField (traceTransportBall ℂ_[p])) p]
  letI : Algebra (ZMod p) (ResidueField O) := ZMod.algebra _ _
  letI : Algebra.IsAlgebraic (ZMod p) (ResidueField O) :=
    (transport_integral_residue O p).1
  let g : ResidueField O →ₐ[ZMod p] ResidueField (traceTransportBall ℂ_[p]) :=
    { f with
      commutes' := fun r => DFunLike.congr_fun
        (show f.comp (algebraMap (ZMod p) (ResidueField O)) =
          algebraMap (ZMod p) (ResidueField (traceTransportBall ℂ_[p])) from
          Subsingleton.elim _ _) r }
  have hs : Function.Surjective g := descend72OriginalSurj34 F p
  constructor
  intro y
  obtain ⟨x,rfl⟩ := hs y
  exact (Algebra.IsAlgebraic.isAlgebraic (R := ZMod p) x).algHom g

#print axioms descend72Algebraic35
end Q484.Crystal
