import Q484.SingleCrystal.ChainSigmaSectionTower
namespace Q484.JointCrystal
open Q484.Height Q484.HeightFull Q484.HeightGrid
noncomputable section
variable {F L A B T G : Type} [Field F] [Field L] [Algebra F L] [Algebra F ℂ]
  [Algebra L ℂ] [IsScalarTower F L ℂ] [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup T] [AddCommGroup G]
  {S : ℂ → ℂ} {Λ quasi : ℤ × ℤ →+ ℂ}
theorem chainSigmaSectionCanonical (h : SigmaPeriods S Λ quasi)
    (u : ℂ →+ G) (exactness : ∀ z, u z = 0 ↔ ∃ a, Λ a = z)
    (p : T →+ A) (κ : p.ker ≃+ Additive Fˣ) (s : A → T) (hs : ∀ a, p (s a) = a)
    (D : SigmaExtension B L) (Log : B → ℂ)
    (realize : ∀ a b c, algebraMap L ℂ ((D.μ a b c).toMul : L) =
      sigmaMultiply S (Log a) (Log b) (Log c))
    (q : A) (Q : B) (e : A →+ B) (tr : T →+ D.Point Q)
    (sec : ∀ a, tr (s a) = D.zeroSection Q (e a))
    (ker : ∀ a, tr (κ.symm (Additive.ofMul a)).val =
      ⟨0,Additive.ofMul (Units.map (algebraMap F L).toMonoidHom a)⟩)
    (log : A → ℂ) (comm : ∀ a, u (Log (e a)) = u (log a))
    (mark : u (Log Q) = u (log q)) (a b : A) :
    algebraMap F ℂ ((κ ⟨s a + s b - s (a+b), by
      change p _ = 0
      rw [map_sub,map_add,hs,hs,hs,sub_self]⟩).toMul : F) =
      sigmaMultiply S (log a) (log b) (log q) := by
  refine chainSigmaSectionTower h u exactness p κ s hs (D.projection Q) (D.kernelValue Q)
    (D.zeroSection Q) (fun _ => rfl) e tr sec ker log Log comm q Q mark ?_ a b
  intro x y
  change algebraMap L ℂ (((D.zeroSection Q x + D.zeroSection Q y -
    D.zeroSection Q (x+y)).value).toMul : L) = _
  rw [D.sub_value_same Q, SigmaExtension.add_value]
  · change algebraMap L ℂ (((0 : Additive Lˣ) + 0 + D.μ x y Q - 0).toMul : L) = _
    rw [zero_add,zero_add,sub_zero]
    exact realize x y Q
  · rfl
#print axioms chainSigmaSectionCanonical
end
end Q484.JointCrystal
