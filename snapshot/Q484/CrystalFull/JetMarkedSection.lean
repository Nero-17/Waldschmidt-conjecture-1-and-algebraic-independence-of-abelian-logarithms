import Q484.CrystalFull.JetFrameData
import Q484.CrystalFull.JetTorsionFamily
import Q484.CrystalFull.JetFieldEmbedded

namespace Q484.CrystalFull
open MvPowerSeries Matrix

structure JetMarkedSection (K Ω G : Type*) [Field K] [Field Ω] [Algebra K Ω]
    [AddCommGroup G] (x y b c B α β : PowerSeries K) where
  D : Derivation K Ω Ω
  ι : PowerSeries K →+* Ω
  inj : Function.Injective ι
  diff : ∀ f, D (ι f) = ι (PowerSeries.derivative f)
  smooth : (2*ι c)^3-27*(ι B)^2 ≠ 0
  P : G → JetPoint Ω
  curve : ∀ U, U ≠ 0 → (P U).y^2 = 4*(P U).x^3-2*ι c*(P U).x-ι B
  chord : ∀ U V, U ≠ 0 → V ≠ 0 → U ≠ V → U ≠ -V →
      ∃ a, JetChord (P U) (P V) (P (U+V)) a
  nz : ∀ U, (2 : ℕ) • U ≠ 0 → (P U).y ≠ 0
  n : ℕ
  m : ℕ
  hn : 0 < n
  hm : Odd m
  hc : Nat.Coprime m n
  T : G
  S : G
  hT : n • T = 0
  hS : m • S = 0
  ht : T ≠ 0
  hs : S ≠ 0
  hx : ι x = (P T).x
  hy : ι y = (P T).y
  hb : ι b = (P T).b
  dA : D (2*ι c) = -4*ι α*(2*ι c)-6*ι β*ι B
  dB : D (ι B) = -6*ι α*ι B-ι β*(2*ι c)^2/3

variable {σ K Ω G : Type*} [Fintype σ] [NormedField K] [CharZero K]
  [IsUltrametricDist K] [Field Ω] [CharZero Ω] [Algebra K Ω] [AddCommGroup G]

theorem JetMarkedSection.jets {u : K} (a : JetFrameData σ K u)
    (z : Fin 3 → PowerSeries K) (B α β k l : PowerSeries K)
    (q : JetMarkedSection K Ω G (z 0) (z 1) (z 2) a.c.val B α β)
    (hk : 6*k = a.c.val*β) (hl : 2*l = β)
    (flow : a.L.map PowerSeries.derivative = !![α,β;-k,-α] * a.L) :
    ∃ g : Fin 3 → MvPowerSeries (Option σ) K,
      (∀ i, jetZeroRestriction (g i) = z i) ∧ jetFrameAlong a g ∧
      pderiv none (g 0) = jetULift β*g 1*g 2-2*jetULift β*g 0^2-2*jetULift α*g 0+4*jetULift k ∧
      pderiv none (g 1) = jetULift β*(6*g 0^2-jetULift a.c.val)*g 2-
        (3*jetULift α+3*jetULift β*g 0)*g 1 ∧
      pderiv none (g 2) = (jetULift β*g 0-jetULift α)*g 2-jetULift l*g 1 := by
  have h (j : σ) := jetMovingColumn_flow a.L α β k (a.B *ᵥ a.ξ j) flow
  obtain ⟨X,Y,Z,x,y,b,dx,dy,db,hx,hy,hb⟩ := jetTorsionFamily q.D q.ι q.inj q.diff
    (z 0) (z 1) (z 2) a.c.val B α β k l q.smooth hk hl q.P q.curve q.chord q.nz
    q.n q.m q.hn q.hm q.hc q.T q.S q.hT q.hS q.ht q.hs q.hx q.hy q.hb q.dA q.dB
    (fun j => jetMovingColumn a.L (a.B *ᵥ a.ξ j) 0)
    (fun j => jetMovingColumn a.L (a.B *ᵥ a.ξ j) 1)
    (fun j => (h j).1) (fun j => (h j).2)
  refine ⟨![X,Y,Z],?_,⟨dx,dy,db⟩,hx,hy,hb⟩
  intro i
  fin_cases i
  · exact x
  · exact y
  · exact b

end Q484.CrystalFull
