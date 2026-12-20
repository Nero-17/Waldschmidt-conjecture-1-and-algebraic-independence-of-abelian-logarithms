import Q484.HeightComplex.PoleTorus
import Q484.HeightFull.MarkedUnitSigma
namespace Q484.Height
open MarkedProjection MarkedUnit
set_option maxHeartbeats 1800000
variable {B A F : Type} [AddCommGroup B] [AddCommGroup A] [Field F]
    (D : SigmaExtension A F) (φ : B →+ A)

theorem hpSigmaTorValue {T : Type} [AddCommGroup T] (b : B)
    (p : T →+ B) (κ : p.ker ≃+ Additive Fˣ) (S : B → T) (hs : ∀ c, p (S c) = c)
    (ψ : T →+ D.Point (φ b))
    (proj : ∀ y, (ψ y).base = φ (p y))
    (ker : ∀ a, ψ (κ.symm a).val = ⟨0,a⟩)
    (y : T) (sec : ψ (S (p y)) = D.zeroSection (φ b) (φ (p y))) :
    markedCoordinate p κ S hs y = (ψ y).value.toMul := by
  let x : p.ker := ⟨y-S (p y),by change p _ = 0; rw [map_sub,hs,sub_self]⟩
  have hx := ker (κ x)
  rw [κ.symm_apply_apply] at hx
  change ψ (y-S (p y)) = _ at hx
  rw [map_sub,sec] at hx
  have he := congrArg SigmaExtension.Point.value hx
  rw [D.sub_value_same (φ b) (proj y)] at he
  change (ψ y).value - 0 = κ x at he
  rw [sub_zero] at he
  exact congrArg Additive.toMul he.symm

theorem hpTorGridValue {Z I R Y : Type} {J : I → Type}
    {T : ∀ i, J i → Type} [∀ i j, AddCommGroup (T i j)]
    (base : Z → I → B) (mark : ∀ i, J i → B)
    (p : ∀ i j, T i j →+ B) (κ : ∀ i j, (p i j).ker ≃+ Additive Fˣ)
    (S : ∀ i j, B → T i j) (hs : ∀ i j c, p i j (S i j c) = c)
    (lift : ∀ i j, Z → T i j) (hl : ∀ i j z, p i j (lift i j z) = base z i)
    (ψ : ∀ i j, T i j →+ D.Point (φ (mark i j)))
    (proj : ∀ i j y, (ψ i j y).base = φ (p i j y))
    (ker : ∀ i j a, ψ i j ((κ i j).symm a).val = ⟨0,a⟩)
    (sec : ∀ i j c, c ≠ 0 → c ≠ mark i j → c ≠ -mark i j →
       ψ i j (S i j c) = D.zeroSection (φ (mark i j)) (φ c))
    (rows : Y → R × Z × (Bool → Fin 2 → B))
    (x : Y → ∀ i j, D.Point (φ (marks mark i j)))
    (hx : ∀ y i j, x y (.inl i) j = ψ i j (lift i j (rows y).2.1)) :
    ∀ y, Good (combined (base (rows y).2.1) (rows y).2.2) (marks mark) →
      ∀ i j, hpMarkedTor p κ S hs lift (rows y).1 (rows y).2.1 (rows y).2.2 i j =
        ((x y i j).value.toMul : F) := by
  intro y hy i j
  cases i with
  | inr _ => exact Empty.elim j
  | inl i =>
    change J i at j
    rw [hx y i j]
    have h := ((combined_good _ _ _).mp hy).1 i
    apply congrArg (fun a : Fˣ => (a : F))
    apply hpSigmaTorValue D φ (mark i j) (p i j) (κ i j) (S i j) (hs i j)
      (ψ i j) (proj i j) (ker i j)
    rw [hl]
    exact sec i j _ h.1 (h.2 j).1 (h.2 j).2
#print axioms hpTorGridValue
end Q484.Height

