import Q484.Unnumbered.AppAPriceN6
import Q484.Unnumbered.AppACoordinateN6

namespace Q484.Tensor
open Q484.Stopping Filter Asymptotics Real

/-- The fixed exponent 1/9 is the only instance of the uniform small-basis
condition needed on this nine-dimensional family. The scale is local to each test. -/
structure FWDistanceTest (κ : Type) [Fintype κ] [DecidableEq κ] (m : ℕ) (z H : ℤ) where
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
  scale : ℝ
  large : 1 < scale
  index : scale ≤ (S.map g.toAddMonoidHom ⊔ T).index
  small : (B : ℝ) ≤ scale ^ ((1:ℝ)/9)
  close : Metric.infDist (fun i => (sepZ (2*Real.pi*Complex.I) z -
      (((z:ℂ)^2 + H*z)/(1+H)) • sepZ (2*Real.pi*Complex.I) 1) (e i).1 (e i).2)
      ((appACoordinatesN6 a).range : Set (Option κ → ℂ)) ≤ 1 / 2^(m^4)

theorem FWDistanceTest.toSide {κ : Type} [Fintype κ] [DecidableEq κ]
    {m : ℕ} {z H : ℤ} (p : FWDistanceTest κ m z H) :
    Nonempty (FWSideTest κ m z H) := by
  obtain ⟨s,hs⟩ := appACoordinateN6 (m := m^4) p.e p.a z H p.close
  exact ⟨⟨p.e,p.he,p.N,p.hn,p.S,p.hm,p.h,p.hs,p.enumS,p.hc,p.g,p.M,p.hg,p.n,p.B,
    p.a,p.lin,p.basis,p.T,p.hT,p.scale,p.large,p.index,p.small,s,hs⟩⟩
theorem fw_distance_exceptional {p : ℕ} (hp : p.Prime) :
    ∃ m : ℕ → ℕ, Tendsto (fun t => (m t : ℝ)) atTop atTop ∧
      (∀ t, (m t).Coprime p) ∧ ∀ (κ : Type) [Fintype κ] [DecidableEq κ]
        (D : ℕ) (grid : ℕ → Finset ℤ) (passes : ℕ → ℤ → Prop)
        [∀ t, DecidablePred (passes t)],
        (∀ᶠ t in atTop, ∀ z ∈ grid t, |(z : ℝ)| ≤ (m t : ℝ)^D) →
        (∀ᶠ t in atTop, ∀ z ∈ grid t, passes t z → Nonempty (FWDistanceTest κ (m t) z
          ((2 : ℤ)^⌊(19/20 : ℝ) * (log (m t) / log 2)⌋₊ - 1))) →
        (fun t => ((grid t).filter (passes t)).card : ℕ → ℝ)
          =o[atTop] (fun t => (m t : ℝ)) := by
  obtain ⟨m,hm,hp',h⟩ := fw_side_exceptional hp
  refine ⟨m,hm,hp',?_⟩
  intro κ _ _ D grid passes _ hg he
  apply h κ D grid passes hg
  filter_upwards [he] with t ht
  intro z hz hpass
  obtain ⟨w⟩ := ht z hz hpass
  exact w.toSide

#print axioms FWDistanceTest.toSide
#print axioms fw_distance_exceptional
end Q484.Tensor

