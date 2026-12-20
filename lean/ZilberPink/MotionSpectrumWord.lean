import ZilberPink.MotionReturnTest
import ZilberPink.ReturnTraceShort

/-!
# Ordinary trace spectra of moving equations from one loop alphabet
-/

namespace ZilberPink.ScottMotion

open Set Function Filter Matrix Coordinates PathCover Fuchsian Fuchsian.Infinitesimal
open Equations Equations.Filtered PlaneVariation ConjugateReturn AffineLine
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r l n : ℕ} {P D : Finset ℂ} {x : punctured P} {y : punctured D} {w : ℂ}
    {A : ℂ → Mat r} {L : Mat r} {S : Set (Path x x)}

def spectrumAt (D : Finset ℂ) (w : ℂ) (A : ℂ → Mat r) :=
  {t : ℂ | ∃ (y : punctured D) (γ : Path y y), y.val = w ∧ (returnMatrix A γ 1).trace = t}

theorem spectrumAt_eq_range (x : punctured P) (ha : AnalyticOnNhd ℂ A (punctured P)) (hL : L.det ≠ 0) :
    spectrumAt P x.val A = range fun g => (returnRep ha x hL g).trace := by
  ext t
  constructor
  · rintro ⟨y,γ,hy,he⟩
    have hx := Subtype.ext hy
    subst y
    exact ⟨.fromPath (.mk γ),by dsimp only;rw [returnRep_loop,return_trace ha hL γ,he]⟩
  rintro ⟨g,rfl⟩
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  change FundamentalGroup.fromPath (.mk γ) = g at hγ
  subst g
  exact ⟨x,γ,rfl,by dsimp only;rw [returnRep_loop,return_trace ha hL γ]⟩

def wordTrace (S : Set (Path x x)) (A : ℂ → Mat r) (L : Mat r) (b : List S) :=
  (b.map fun γ : S => returnMatrix A γ.val L).prod.trace

theorem spectrumAt_eq_words (hm : MovingTests D x S) (ha : AnalyticOnNhd ℂ A (punctured D)) (hL : L.det ≠ 0) :
    spectrumAt D x.val A = range (wordTrace S A L) := by
  obtain ⟨y,f,hy,hg,he⟩ := hm
  rw [← hy,spectrumAt_eq_range y ha hL]
  let T := fun γ : S => FundamentalGroup.fromPath (.mk (f γ.val))
  let ρ := returnRep ha y hL
  have ht (γ : S) : ρ (T γ) = returnMatrix A γ.val L := by
    unfold ρ T
    rw [returnRep_loop]
    exact congrFun (framedReturn_eq_of_path (he γ.val γ.property) (fun t : ℂ × ℂ => A t.2) (fun _ => L)) 0
  have hw (b : List S) : ρ (b.map T).prod = (b.map fun γ : S => returnMatrix A γ.val L).prod := by
    induction b with
    | nil => simp
    | cons c b ih => simp only [List.map_cons,List.prod_cons,map_mul,ih,ht]
  have hb (g : FundamentalGroup (punctured D) y) : ∃ b : List S, (b.map T).prod = g := by
    have h : g ∈ Submonoid.closure ((fun γ => FundamentalGroup.fromPath (.mk γ)) '' (f '' S)) := by rw [hg];trivial
    induction h using Submonoid.closure_induction with
    | one => exact ⟨[],rfl⟩
    | mem g h =>
      obtain ⟨_,⟨γ,hγ,rfl⟩,rfl⟩ := h
      exact ⟨[⟨γ,hγ⟩],by simp [T]⟩
    | mul a b _ _ ha hb =>
      obtain ⟨u,rfl⟩ := ha
      obtain ⟨v,rfl⟩ := hb
      exact ⟨u++v,by rw [List.map_append,List.prod_append]⟩
  apply Subset.antisymm
  · rintro t ⟨g,rfl⟩
    obtain ⟨b,rfl⟩ := hb g
    exact ⟨b,(congrArg trace (hw b)).symm⟩
  rintro t ⟨b,rfl⟩
  exact ⟨_,congrArg trace (hw b)⟩

end
end ZilberPink.ScottMotion
