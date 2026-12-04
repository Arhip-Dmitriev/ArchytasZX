"""F89: the path-sum gate of the concrete Lean export."""

from __future__ import annotations

from archytaszx.algebra import pathsum
from archytaszx.algebra.dimension import Dim
from archytaszx.diagram.generators import Z_SPIDER
from archytaszx.diagram.graph import Diagram, Direction, PortRef
from archytaszx.semantics import kernel


def _plus() -> Diagram:
    """One one-output qubit Z state on the boundary."""
    diagram = Diagram()
    z = diagram.add_node(Z_SPIDER, input_dims=[], output_dims=[Dim.concrete(2)])
    diagram.set_boundary_outputs([PortRef(z, Direction.OUTPUT, 0)])
    return diagram


def test_stuck_path_sums_counts_a_failed_reduction_as_stuck() -> None:
    x, y = _plus(), _plus()
    assert not kernel._stuck_path_sums(x, y)
    original = pathsum.reduce

    def failing(ps: pathsum.PathSum) -> pathsum.PathSum:
        raise pathsum.PathSumUnsupported("an XOR lift of more than 1048576 terms")

    pathsum.reduce = failing
    try:
        assert kernel._stuck_path_sums(x, y)
    finally:
        pathsum.reduce = original
