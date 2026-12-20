import Q484.Unnumbered.EqualSide
import Q484.Unnumbered20.SmallBound
import Q484.Unnumbered20.SmallLimit

namespace Q484.Unnumbered20
open Q484.Tensor Q484.Stopping Filter Asymptotics Real

structure SmallNode (κ : Type) [Fintype κ] [DecidableEq κ] (m : ℕ) (z H : ℤ) where
  e : Option κ ≃ Fin 3 × Fin 3
  he : e none = (0,0)
  N : ℕ
  hn : NeZero N
  S : AddSubgroup (Fin 3 × Fin 3 → ZMod N)
  hm : S.index = m
  h : Matrix (Fin 3) (Fin 3) ℂ
  hs : h.transpose = h
  enumS : Fintype S
  hc : letI : NeZero N := hn
       letI : Fintype S := enumS
       ∃ U : Matrix (Multiplicative (Fin 3 × Fin 3 → ZMod N)) (Multiplicative S × Fin m) ℂ,
         U * sampleJets (latticePair S) (latticeNode (fun i : Fin 3 × Fin 3 => h i.1 i.2)) m = 1
  g : (Fin 3 × Fin 3 → ZMod N) ≃+ (Fin 3 × Fin 3 → ZMod N)
  M : Matrix (Fin 3) (Fin 3) (ZMod N)
  hg : ∀ x i j, g x (i,j) = ∑ k, ∑ l, M i k * M j l * x (k,l)
  n : ℕ
  B : ℕ
  a : Fin (n+1) → Option κ → ℤ
  lin : LinearIndependent ℂ (fun i => integralForm ℂ (a i))
  basis : ∀ i j, (a i j).natAbs ≤ B
  T : AddSubgroup (Fin 3 × Fin 3 → ZMod N)
  hT : ∀ X, sepInSpan a X → (fun i => (X (e.symm i) : ZMod N)) ∈ T
  pos : 1 ≤ B
  s : Fin (n+1) → ℂ
  dist : ∀ i, ‖(sepZ (2*Real.pi*Complex.I) z -
      (((z:ℂ)^2 + H*z)/(1+H)) • sepZ (2*Real.pi*Complex.I) 1) (e i).1 (e i).2 -
      ∑ j, s j * (a j i : ℂ)‖ ≤ 1 / 2^(m^4)

variable {κ : Type} [Fintype κ] [DecidableEq κ]

theorem SmallNode.test {m : ℕ} {z H : ℤ} (p : SmallNode κ m z H)
    {D : ℝ} (hD : 1 < D)
    (hd : D ≤ ((p.S.map p.g.toAddMonoidHom ⊔ p.T).index : ℝ))
    (hb : 9 * log (p.B : ℝ) ≤ log D) :
    Nonempty (EqualSideTest κ m z H) := by
  obtain ⟨u,_⟩ := integralForm_column_basis _ p.lin
  have hc := Fintype.card_le_of_injective (fun i => p.e (u i)) (p.e.injective.comp u.injective)
  simp only [Fintype.card_prod,Fintype.card_fin] at hc
  obtain ⟨hi,hp⟩ := small_bound p.pos (show p.n + 1 ≤ 9 by omega) hD hd hb
  exact ⟨⟨p.e,p.he,p.N,p.hn,p.S,p.hm,p.h,p.hs,p.enumS,p.hc,p.g,p.M,p.hg,
    p.n,p.B,p.a,p.lin,p.basis,p.T,p.hT,hi,hp,p.s,fun i => (p.dist i).trans (small_error m)⟩⟩

theorem small_use {ι : Type*} {l : Filter ι} {m : ι → ℕ} {z H : ι → ℤ}
    (p : ∀ i, SmallNode κ (m i) (z i) (H i)) {D : ι → ℝ}
    (hD : Tendsto D l atTop)
    (hd : ∀ᶠ i in l, D i ≤ (((p i).S.map (p i).g.toAddMonoidHom ⊔ (p i).T).index : ℝ))
    (hB : (fun i => log ((p i).B : ℝ)) =o[l] (fun i => log (D i)))
    (hm : (fun i => log (D i)) =o[l] (fun i => log (m i : ℝ))) :
    ∀ᶠ i in l, Nonempty (EqualSideTest κ (m i) (z i) (H i)) := by
  filter_upwards [hd,(small_limit (B := fun i => (p i).B) (m := m) hD hB hm 9).2] with i hi hb
  exact (p i).test hb.1 hi hb.2

#print axioms small_use
end Q484.Unnumbered20
