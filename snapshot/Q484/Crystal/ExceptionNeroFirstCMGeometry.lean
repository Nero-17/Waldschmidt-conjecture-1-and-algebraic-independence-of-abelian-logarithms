import Q484.Crystal.ExceptionNeroFirstCMColumns
import Q484.Crystal.ExceptionNeroFirstCMPeriod
import Q484.Crystal.ExceptionNeroFirstCMFactor
import Q484.Crystal.ExceptionNeroFirstComplexActual
import Q484.Crystal.ExceptionNeroFirstPeriodComparison

namespace Q484.Crystal.NeroFirstCopy
open Finset
open scoped Classical
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ
set_option maxHeartbeats 1200000

theorem firstCMGeometry {I J L F : Type} [Fintype I] [DecidableEq I]
    [Field L] [CharZero L] [Algebra L ℂ] [Field F] {k : ℕ}
    (bar : L ≃+* L) (hb : ∀ x, bar (bar x) = x)
    (w₀ : L) (hw : bar w₀ = -w₀) (hsq : w₀^2 = -3)
    (basis : ∀ x : L, ∃ r s : ℚ, x = (r : L) + (s : L)*w₀)
    (δ : ℂ) (hd : δ ≠ 0)
    (Ω : I → M₂) (Ω' : I × Fin 4 → M₂) (Ω₀ : M₂)
    (A : I × Fin 4 → Matrix (Fin 2) (Fin 2) F)
    (B : I × Fin 4 → Matrix (Fin 2) (Fin 2) ℚ)
    (σ : F →+* ℂ)
    (hΩ : ∀ i, (Ω i).det = δ) (ha : ∀ l, (A l).det = 1)
    (hB : ∀ l, (B l).det = 1)
    (period : ∀ l, (A l).map σ * Ω l.1 = Ω' l * (B l).map (Rat.castHom ℂ))
    (C : Matrix (Fin 2) (Fin 2) ℚ) (hC : C*C=(-3:ℚ) • 1)
    (hΩ₀ : Ω₀.det = δ)
    (cm : !![algebraMap L ℂ w₀,0;0,-algebraMap L ℂ w₀] * Ω₀ =
      Ω₀ * C.map (Rat.castHom ℂ))
    (word : J → Fin k → I × Fin 4) (first : Fin k)
    (Φ : J → (Fin k → Fin 2) → L)
    (bal : ∀ j u, doubleRow w₀ Φ (fun i => neroFlatMate bar (Φ i)) j u ≠ 0 → ∀ i,
      ((univ.filter fun t => (doubleWord word j t).1 = i).filter fun t => u t = 0).card =
      ((univ.filter fun t => (doubleWord word j t).1 = i).filter fun t => u t = 1).card) :
    let Ψ := doubleRow w₀ Φ (fun i => neroFlatMate bar (Φ i))
    (∀ i, (δ • (Ω i)⁻¹).det = δ) ∧
    (∀ l, (Ω' l).det = δ) ∧
    (∀ l, (δ • (Ω' l)⁻¹).det = δ) ∧
    (∀ l, (δ • (Ω' l)⁻¹) * (A l).map σ = (B l).map (Rat.castHom ℂ) * (δ • (Ω l.1)⁻¹)) ∧
    (δ • Ω₀⁻¹).det = δ ∧
    ∃ (q : Bool × J → (Fin k → Fin 2) → ℚ) (β : ℂ), β ≠ 0 ∧
      ∀ j b, (∑ a, (q j a : ℂ) * wordTensor (doubleWord word) first
        (fun _ => δ • Ω₀⁻¹) j a b) = β * algebraMap L ℂ (Ψ j b) := by
  intro Ψ
  obtain ⟨hu,ho,hs,hx⟩ := firstPeriodComparison σ δ hd Ω Ω' A B hΩ ha hB period
  obtain ⟨hc,hdet⟩ := firstCMPeriod Ω₀ _ _ δ hΩ₀ hd cm
  refine ⟨hu,ho,hs,hx,hdet,?_⟩
  obtain ⟨a,b,hp,eq⟩ := firstCMColumns C hC w₀ bar hw hsq
  let P : Matrix (Fin 2) (Fin 2) L := !![a,bar a;b,bar b]
  let ρ := algebraMap L ℂ
  have hn : w₀ ≠ 0 := by
    intro h
    rw [h] at hsq
    norm_num at hsq
  have hpc : (P.map ρ).det ≠ 0 := by
    rw [show (P.map ρ).det = ρ P.det from (ρ.map_det P).symm]
    exact (map_ne_zero ρ).mpr hp
  have hcast : (C.map (Rat.castHom L)).map ρ = C.map (Rat.castHom ℂ) := by
    ext i j
    simp [Matrix.map_apply]
  have hdiag : (!![w₀,0;0,-w₀] : Matrix (Fin 2) (Fin 2) L).map ρ =
      !![ρ w₀,0;0,-ρ w₀] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have ep := congrArg (fun M : Matrix (Fin 2) (Fin 2) L => M.map ρ) eq
  change (C.map (Rat.castHom L) * P).map ρ = (P * !![w₀,0;0,-w₀]).map ρ at ep
  rw [Matrix.map_mul,Matrix.map_mul,hcast,hdiag] at ep
  obtain ⟨v,hv,hw',ev⟩ := firstCMFactor (P.map ρ) (δ • Ω₀⁻¹) (C.map (Rat.castHom ℂ))
    (ρ w₀) hpc (by rw [hdet]; exact hd) ep hc ((map_ne_zero ρ).mpr hn)
  obtain ⟨q,β,hβ,_,hq⟩ := firstComplexActual bar hb w₀ hw hn basis a b hp word first Φ bal v hv hw' ρ
  refine ⟨q,β,hβ,?_⟩
  rw [ev]
  exact hq

#print axioms firstCMGeometry
end Q484.Crystal.NeroFirstCopy
