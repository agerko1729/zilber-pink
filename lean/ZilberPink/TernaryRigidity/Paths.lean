import ZilberPink.PlaneBranchLoops
import ZilberPink.SPPower
import ZilberPink.TraceCorrespondence.PairedLoops
import ZilberPink.TraceCorrespondence.Transfer

/-!
# Common lifts through a network of polynomial correspondences

Simultaneous lifting works on a finite-index subgroup of ordinary loops.
-/

namespace ZilberPink.RiemannCover
open Filter Function Set PathCover
open scoped Topology
noncomputable section
variable {P : Finset ℂ} {x y b : punctured P} {G : Type} [Group G]
variable (ρ : Completed b →* G)

def along (p : Path x b) : Loops x →* G :=
  ((ρ.comp (changeCompleted p)).comp (Trace.eta _))

end
end ZilberPink.RiemannCover

namespace ZilberPink.RiemannCover
open PathCover Path.Homotopic.Quotient MvPolynomial
noncomputable section
variable {P : Finset ℂ} {x y b a d v w : punctured P}

def PairedPath (q : MvPolynomial (Fin 2) ℂ) (s : Path x a) (t : Path y d) :=
  ∀ r, eval ![(s r).val,(t r).val] q = 0 ∧ eval ![(s r).val,(t r).val] (pderiv 1 q) ≠ 0

variable {q : MvPolynomial (Fin 2) ℂ} {s : Path x a} {t : Path y d}

theorem PairedPath.symm (h : PairedPath q s t) : PairedPath q s.symm t.symm :=
  fun r => h (unitInterval.symm r)

theorem PairedPath.trans {k : Path a v} {l : Path d w} (h : PairedPath q s t) (hh : PairedPath q k l) :
    PairedPath q (s.trans k) (t.trans l) := by
  intro r
  rw [Path.trans_apply, Path.trans_apply]
  split
  · exact h _
  exact hh _

theorem Paired.move {g : Loops x} {u : Loops y} (hp : Paired q g u) (h : PairedPath q s t) :
    Paired q (changeLoops s g) (changeLoops t u) := by
  obtain ⟨γ, δ, rfl, rfl, he⟩ := hp
  exact ⟨s.symm.trans (γ.trans s), t.symm.trans (δ.trans t), rfl, rfl,
    h.symm.trans ((show PairedPath q γ δ from he).trans h)⟩

theorem changeLoops_path (s : Path x a) (p : Path a b) (g : Loops x) :
    changeLoops (s.trans p) g = changeLoops p (changeLoops s g) := by
  change (mk (s.trans p).symm).trans (g.toPath.trans (mk (s.trans p))) =
    (mk p.symm).trans (((mk s.symm).trans (g.toPath.trans (mk s))).trans (mk p))
  rw [Path.trans_symm, mk_trans, mk_trans]
  simp only [trans_assoc]

theorem changeLoops_homotopy {p k : Path x b} (h : mk p = mk k) (g : Loops x) :
    changeLoops p g = changeLoops k g := by
  change (mk p).symm.trans (g.toPath.trans (mk p)) = (mk k).symm.trans (g.toPath.trans (mk k))
  rw [h]

end
end ZilberPink.RiemannCover

/-!
## Simultaneous lifts through a finite graph of correspondences

Use one dependent tuple of loops, indexed by vertices. If the
graph has a cycle, the final loop is literally the initial loop
-/

namespace ZilberPink.PlaneBranch

open Coordinates Set Function Filter RiemannCover
open AffineLine MvPolynomial PathCover
open private Sq zeros closed dense_of_visits from ZilberPink.PlaneBranchModel
open private finiteIndex_image from ZilberPink.MultisectionIndex
open scoped Topology
noncomputable section
variable {P : Finset ℂ} {m : ℕ} {E : Type}

structure Network (m : ℕ) (E : Type) where
  src : E → Fin m
  dst : E → Fin m
  q : E → Poly

namespace Network
variable (N : Network m E)

def Good (y : Fin m → Space P) : Prop :=
  ∀ k, eval ![coord (y (N.src k)), coord (y (N.dst k))] (N.q k) = 0 ∧
       eval ![coord (y (N.src k)), coord (y (N.dst k))] (pderiv 1 (N.q k)) ≠ 0

def Lifts (y : Fin m → Space P) (i : Fin m) : Prop :=
  ∃ H : Subgroup (Loops (planePoint (y i))), H.FiniteIndex ∧ ∀ g ∈ H,
    ∃ w : ∀ j, Loops (planePoint (y j)), w i = g ∧
      ∀ k, Paired (N.q k) (w (N.src k)) (w (N.dst k))

theorem lifts_of_model (B : ModelObj) (a : Fin m → B.X → Space P)
    (ha : ∀ j, B.M.RegularInCharts (model P) (a j)) (i : Fin m) (hd : DenseRange (a i))
    (hh : ∀ z, N.Good (fun j => a j z)) (z : B.X) :
    N.Lifts (fun j => a j z) i := by
  let H := ((ha i).loops z).range
  haveI : H.FiniteIndex := (ha i).finiteIndex_of_denseRange (A := B) (B := ThreePointOptima.base P) hd (B.M.point z)
  let p := planeLoops (a i z)
  refine ⟨H.map p, finiteIndex_image p (planeLoops_bijective (a i z)).2 H, ?_⟩
  rintro g ⟨_,⟨w, rfl⟩, hg⟩
  obtain ⟨t, ht⟩ := Path.Homotopic.Quotient.mk_surjective w.toPath
  change FundamentalGroup.fromPath (.mk t) = w at ht
  subst w
  let γ (j : Fin m) := ((ha j).onPath t).map (classicalLine P).symm.continuous
  refine ⟨fun j => FundamentalGroup.fromPath (.mk (γ j)), hg, fun k => ?_⟩
  exact ⟨γ _, γ _, rfl, rfl, fun r => hh (B.M.value (t r)) k⟩

private theorem closed_equations (A : ModelObj) (a : Fin m → A.X → Space P)
    (ha : ∀ j, A.M.RegularInCharts (model P) (a j)) (k : E) (p : Poly) :
    IsClosed {u : A.X | eval ![coord (a (N.src k) u), coord (a (N.dst k) u)] p = 0} :=
  (closed P P p).preimage ((ha (N.src k)).segreMk (ha (N.dst k))).continuous

private theorem surj_slots {B : ModelObj} (i : Fin m) :
    Surjective (fun z : (B.power B m).X => fun j => B.slot B m j z) := by
  intro v
  obtain ⟨y, hy⟩ := B.exists_pack B m (v i, List.ofFn v) List.length_ofFn
  exact ⟨y, List.ofFn_injective ((B.pack_slots B m y).symm.trans (congrArg Prod.snd hy))⟩

theorem frequent_lifts [Finite E] {y : ℂ → Fin m → Space P} {i : Fin m} {x : ℂ}
    (hi : ∀ᶠ t in 𝓝[≠] (0 : ℂ), coord (y t i) = x+t)
    (hv : ∃ᶠ t in 𝓝[≠] (0 : ℂ), N.Good (y t)) :
    ∃ᶠ t in 𝓝[≠] (0 : ℂ), N.Good (y t) ∧ N.Lifts (y t) i := by
  classical
  let B := ThreePointOptima.base P
  let A := B.power B m
  let a : Fin m → A.X → Space P := B.slot B m
  have ha (j) : A.M.RegularInCharts (model P) (a j) := B.slot_regular B m j
  have hs : Surjective (fun z : A.X => fun j => a j z) := surj_slots (B := B) i
  choose u hu using fun t => hs (y t)
  let V (k : E) (p : Poly) := {z : A.X | eval ![coord (a (N.src k) z), coord (a (N.dst k) z)] p = 0}
  let C := ⋂ k, V k (N.q k)
  let U := ⋂ k, (V k (pderiv 1 (N.q k)))ᶜ
  have hc : IsClosed C := isClosed_iInter fun k => N.closed_equations A a ha k _
  have ho : IsOpen U := isOpen_iInter_of_finite fun k => (N.closed_equations A a ha k _).isOpen_compl
  have he (z : A.X) : z ∈ C ∩ U ↔ N.Good (fun j => a j z) := by
    simp only [C, U, V, mem_inter_iff, mem_iInter, mem_compl_iff, mem_setOf_eq, Good, forall_and]
  have hf : ∃ᶠ t in 𝓝[≠] (0 : ℂ), u t ∈ C ∩ U := by
    refine hv.mono fun t h => (he _).mpr ?_
    simpa only [hu] using h
  obtain ⟨Y, L, hl, hb⟩ := exists_frequent_piece (A := A) hc ho hf
  let F (j) := a j ∘ L.val
  have hF (j) : L.B.M.RegularInCharts (model P) (F j) := (ha j).comp L.regular
  have hg (z : L.B.X) : N.Good (fun j => F j z) := (he _).mp (hl (mem_range_self z))
  have hj : ∃ᶠ t in 𝓝[≠] (0 : ℂ), ∃ z, (fun j => F j z) = y t :=
    hb.mono fun t ⟨z, hz⟩ => ⟨z,(congrArg (fun v j => a j v) hz).trans (hu t)⟩
  have hd : DenseRange (F i) := by
    refine dense_of_visits (F i) (x := x) ((hj.and_eventually hi).mono ?_)
    rintro t ⟨⟨z, hz⟩, ht⟩
    exact ⟨z,(congrArg coord (congrFun hz i)).trans ht⟩
  refine hj.mono fun t ⟨z, hz⟩ => ?_
  rw [←hz]
  exact ⟨hg z, N.lifts_of_model L.B F hF i hd hg z⟩

end Network
end
end ZilberPink.PlaneBranch

namespace ZilberPink.PlaneBranch.Network
open PathCover RiemannCover Coordinates AffineLine
noncomputable section
variable {P : Finset ℂ} {m : ℕ} {E G : Type} [Group G]
  {N : Network m E} {y : Fin m → Space P} {b : punctured P}

inductive Walk (N : Network m E) (S : E → G) : Fin m → Fin m → G → Prop
  | refl (i) : Walk N S i i 1
  | step (k) : Walk N S (N.src k) (N.dst k) (S k)
  | trans {i j l u v} : Walk N S i j u → Walk N S j l v → Walk N S i l (v*u)
  | symm {i j u} : Walk N S i j u → Walk N S j i u⁻¹

variable {i j : Fin m} {u v : G} {S : E → G}

theorem Walk.intertwine (h : Walk N S i j u) (R : Fin m → G)
    (hr : ∀ k, S k * R (N.src k) = R (N.dst k) * S k) :
    u * R i = R j * u := by
  induction h with
  | refl i => simp
  | step k => exact hr k
  | trans _ _ h₁ h₂ => rw [mul_assoc, h₁,←mul_assoc, h₂, mul_assoc]
  | @symm i j u _ h =>
    simpa only [mul_assoc, mul_inv_cancel, mul_one, inv_mul_cancel_left] using
      congrArg (fun a => u⁻¹ * a * u⁻¹) h.symm

end
end ZilberPink.PlaneBranch.Network
