import Mathlib

inductive Depth3cInhomogeneity where
  | plus
  | minus
  | rho
  deriving DecidableEq

def depth3cAdmissible (N minusCount rhoCount : ℕ)
    (placement : ℕ → Depth3cInhomogeneity) : Prop :=
  let sites := Finset.Icc 1 N
  placement N ≠ .rho ∧
    (sites.filter (fun i => placement i = .minus)).card = minusCount ∧
    (sites.filter (fun i => placement i = .rho)).card = rhoCount

/-- The factors of the transfer-matrix product in matrix order, given by their supports.
The two gate occurrences on a rho bond occupy separate positions in the list. -/
def depth3cCircuit (N : ℕ) (placement : ℕ → Depth3cInhomogeneity) : List (Finset ℕ) :=
  let bonds := (List.range (N - 1)).map Nat.succ
  let firstPass :=
    (bonds.reverse.filter (fun i => decide (placement i ≠ .plus))).map
      (fun i => ({i, i + 1} : Finset ℕ))
  let secondPass :=
    (bonds.filter (fun i => decide (placement i ≠ .minus))).map
      (fun i => ({i, i + 1} : Finset ℕ))
  if placement N = .minus then
    [{N}] ++ firstPass ++ [{1}] ++ secondPass
  else
    firstPass ++ [{1}] ++ secondPass ++ [{N}]

/-- Layer numbers follow matrix product order, with the rightmost layer acting first. -/
def depth3cSchedulable (gates : List (Finset ℕ)) (d : ℕ) : Prop :=
  ∃ layer : Fin gates.length → Fin d,
    ∀ i j : Fin gates.length, i < j →
      (∃ site : ℕ, site ∈ gates[i.val]'(i.isLt) ∧ site ∈ gates[j.val]'(j.isLt)) →
      layer i < layer j

/-- Equation (77), with sites numbered from 1. -/
def depth3cPlacement (rhoCount i : ℕ) : Depth3cInhomogeneity :=
  if 0 < i ∧ i % 3 = 0 then .minus
  else if i % 3 = 2 ∧ i < 3 * rhoCount then .rho
  else .plus

def wishpool_target_prop : Prop :=
  ∀ m r : ℕ, 2 ≤ m → 1 ≤ r → r ≤ m - 1 →
    let N := 3 * m - 2
    let placement := depth3cPlacement r
    depth3cAdmissible N (m - 1) r placement ∧
      depth3cSchedulable (depth3cCircuit N placement) 4 ∧
      (∀ (other : ℕ → Depth3cInhomogeneity) (d : ℕ),
        depth3cAdmissible N (m - 1) r other →
        depth3cSchedulable (depth3cCircuit N other) d →
        4 ≤ d)
