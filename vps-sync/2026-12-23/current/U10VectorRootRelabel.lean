import U10VectorPeriodLabels
import Q484.Smooth.GlobalSignedResidue

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.OneEquation
open Q484.Geometry Q484.Readout Q484.U3Common Q484.Mixed Q484.Smooth Matrix
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

private theorem u10SignedShift {F : Type} [Field F] {N : ℕ} [NeZero N]
    (τ : F →+* ℂ) (ζ : F) (κ : (ZMod N)ˣ) (hκ : τ ζ = ZMod.stdAddChar κ.val)
    (s : ℤ) (x : ZMod N) :
    τ ((ζ ^ s) ^ x.val) = (ZMod.stdAddChar (κ.val * x)) ^ s := by
  have hp (m : ℕ) : ZMod.stdAddChar κ.val ^ m =
      ZMod.stdAddChar (κ.val * (m : ZMod N)) := by
    induction m with
    | zero => simp [AddChar.map_zero_eq_one]
    | succ m ih => rw [pow_succ, ih, Nat.cast_succ, mul_add, mul_one, AddChar.map_add_eq_mul]
  rw [map_pow, map_zpow₀, hκ, ← zpow_natCast, ← _root_.zpow_mul, mul_comm s,
    _root_.zpow_mul, zpow_natCast, hp, ZMod.natCast_zmod_val]

variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K}
    (E : VectorExtension A) {n : ℕ}
    (Ω : Type) [Field Ω] [Algebra K Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Algebra K ℂ] (R : E.points) (per : Periods E R n)
    (N : ℕ) [NeZero N] (L : IntermediateField K Ω)

/-- The character family and the original root are common to all rows.
The standard root for each embedding belongs to the same intermediate field. -/
theorem u10VectorRootRelabel (k d : ℕ) (β : Type) (σ₀ : L →ₐ[ℚ] ℂ)
    (chars : SameLevelCharacters N k d β σ₀.toRingHom)
    (reps : Finset (L →ₐ[ℚ] ℂ))
    (Q : ↥reps → fieldRows E.total L)
    (a : ↥reps → (Fin n → ZMod N) →+ fieldRows E.total L)
    (rows : ∀ ρ : ↥reps, U10PeriodRow E Ω R per N L ρ.val (Q ρ) (a ρ))
    (rel : ∀ ρ τ : ↥reps, GridRelabel (Q ρ) (Q τ) (a ρ) (a τ)) :
    let G := Multiplicative (Fin d → ZMod N)
    let q : Fin k × β → G → Fin d → ZMod N := divisionQ
    ∃ (ζ : L) (χ : Fin k × β → G → G →* Lˣ),
      σ₀ ζ = ZMod.stdAddChar (1 : ZMod N) ∧ ζ ^ N = 1 ∧
      (∀ r, Function.Bijective (q r)) ∧ (∀ r, Function.Injective (χ r)) ∧
      (∀ r x y, q r (x*y) = q r x + q r y) ∧
      (∀ r x y, χ r (x*y) = χ r x * χ r y) ∧
      (∀ r x y, (χ r x y : L) = ζ ^ (dotProduct (q r x) y.toAdd).val) ∧
      (∀ ρ τ : ↥reps, GridRelabel (Q ρ) (Q τ) (a ρ) (a τ)) ∧
      ∀ ρ : ↥reps, U10VectorPeriodRow E Ω R per N L ρ.val (Q ρ) (a ρ) ∧
        ∃ (κ : (ZMod N)ˣ) (ζ' : L),
          ρ.val ζ = ZMod.stdAddChar κ.val ∧
          ρ.val ζ' = ZMod.stdAddChar (1 : ZMod N) ∧
          ζ' ^ N = 1 ∧ ζ' ^ κ.val.val = ζ ∧
          (∀ (s : ℤ) (u : ZMod N), ρ.val ((ζ' ^ s) ^ u.val) = ZMod.stdAddChar u ^ s) ∧
          (∀ (s : ℤ) (u : ZMod N), ρ.val ((ζ ^ s) ^ u.val) =
            ZMod.stdAddChar (κ.val * u) ^ s) ∧
          (∀ r x y, ρ.val (χ r x y : L) =
            ZMod.stdAddChar (κ.val * dotProduct (q r x) y.toAdd)) ∧
          ∀ r x y (s : ℤ), ρ.val ((χ r x y : L) ^ s) =
            ZMod.stdAddChar (κ.val * dotProduct (q r x) y.toAdd) ^ s := by
  intro G q
  obtain ⟨ζ,hζ,hr,χ,hq,hinj,hadd,hmul,hval⟩ := chars
  obtain ⟨vectors,relabel⟩ := u10VectorPeriodLabelsAll E Ω R per N L reps Q a rows rel
  refine ⟨ζ,χ,hζ,hr,hq,hinj,hadd,hmul,hval,relabel,?_⟩
  intro ρ
  let τ := ρ.val.toRingHom
  obtain ⟨κ,hκ,_⟩ := shiftStandardUnit σ₀.toRingHom ζ hr
    (divisionRoot_exp σ₀.toRingHom ζ hζ) τ
  obtain ⟨ζ',hstd,hback,signed⟩ := globalSignedRoot_exists κ τ ζ hκ
  have root : ζ' ^ N = 1 := by
    apply τ.injective
    rw [map_pow,hstd,← hζ,← map_pow,hr]
    simp only [map_one]
  have shifted := u10SignedShift τ ζ κ hκ
  have value (r : Fin k × β) (x y : G) :
      τ (χ r x y : L) = ZMod.stdAddChar (κ.val * dotProduct (q r x) y.toAdd) := by
    rw [hval]
    simpa only [zpow_one] using shifted 1 (dotProduct (q r x) y.toAdd)
  refine ⟨vectors ρ,κ,ζ',hκ,hstd,root,hback,signed,shifted,value,?_⟩
  intro r x y s
  exact (map_zpow₀ τ (χ r x y : L) s).trans (congrArg (fun z : ℂ => z ^ s) (value r x y))

#print axioms u10VectorRootRelabel
end
end Q484.OneEquation
